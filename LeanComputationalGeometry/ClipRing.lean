import LeanComputationalGeometry.ExactPolygon
import LeanComputationalGeometry.Polygon.WindingTopology
import LeanComputationalGeometry.Polygon.SignedArea

/-!
# Cutting any ring by half-planes (Sutherland–Hodgman)

`Clip.lean` cuts convex hulls.  Here the ring is arbitrary: it need not be convex, and it may
cross itself.  The cut walks around the ring, keeps the vertices of the closed half-plane and adds
the point where an edge crosses its line (`clipRing`).  The result can run along the line and back
(a bridge of no width), so it is compared with the ring by winding numbers and areas and not as a
set of points.

* `windingNumber_clipRing`: **off the line, the winding number is that of the ring on the kept side
  and zero on the other.**
* `windingNumber_clipRings`: the same for several half-planes, so a rectangle can be cut in any
  order, and in strips first (`windingNumber_clipRings_perm`).
* `signedArea2_clipRing_add`: **the areas of the two halves add up to the area of the ring**, so
  tiles neither lose nor gain area.
* `signedArea_piece_gt`: for a ring that crosses itself, a piece can have a *larger* signed area
  than the ring: "no piece is larger than the whole" is a test for simple rings only.
* `windingNumber_const_of_convex`: where no ring crosses a convex set, one point decides for all.
-/

namespace ComputationalGeometry

open Point2D

/-! ## Sums around a list of points -/

section Sums

variable {M : Type*} [AddCommGroup M] (g : Point2D → Point2D → M)

/-- The sum of `g` over the steps from `z` through the list. -/
def pathSum (z : Point2D) : List Point2D → M
  | [] => 0
  | a :: l => g z a + pathSum a l

/-- The sum of `g` over the edges of the closed ring. -/
def ringSum (l : List Point2D) : M :=
  if h : l = [] then 0 else pathSum g (l.getLast h) l

theorem pathSum_append (z : Point2D) (l l' : List Point2D) :
    pathSum g z (l ++ l') = pathSum g z l + pathSum g ((z :: l).getLast (by simp)) l' := by
  induction l generalizing z with
  | nil => simp [pathSum]
  | cons a l ih =>
    rw [List.cons_append, pathSum, pathSum, ih, add_assoc,
      List.getLast_cons (a := z) (List.cons_ne_nil a l)]

/-- It is the sum over the edges of the ring as the rest of the library has it. -/
theorem ringSum_eq (l : List Point2D) :
    ringSum g l = ∑ i, g ((RawPolygon.ofList l).vertex i)
      ((RawPolygon.ofList l).vertex ((RawPolygon.ofList l).next i)) := by
  rcases l with _ | ⟨a, l⟩
  · rw [ringSum, dite_eq_left rfl]
    exact (Finset.sum_of_isEmpty (ι := Fin 0) _).symm
  have key : ∀ (l : List Point2D) (z : Point2D),
      pathSum g z l = ∑ i : Fin l.length, g ((z :: l)[i.val]'(Nat.lt_succ_of_lt i.2)) l[i.val] := by
    intro l
    induction l with
    | nil => intro z; simp [pathSum]
    | cons b l ih =>
      intro z
      rw [pathSum, ih]
      exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) =>
        g ((z :: b :: l)[i.val]'(Nat.lt_succ_of_lt i.2)) ((b :: l)[i.val]'i.2))).symm
  rw [ringSum, dite_eq_right (by simp), pathSum, key]
  show _ = ∑ i : Fin (l.length + 1), g ((a :: l).get i) ((a :: l).get (finRotate (l.length + 1) i))
  rw [Fin.sum_univ_castSucc, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : finRotate (l.length + 1) i.castSucc = i.succ := by simp
    rw [h]
    rfl
  · have h : finRotate (l.length + 1) (Fin.last l.length) = 0 := by simp
    rw [h, List.getLast_eq_getElem]
    rfl

end Sums

/-! ## The cut -/

/-- An affine function; the half-plane is where it is not negative. -/
structure Side where
  /-- Coefficient of `x`. -/
  α : ℝ
  /-- Coefficient of `y`. -/
  β : ℝ
  /-- Constant term. -/
  γ : ℝ
  /-- It is not constant. -/
  ne : α ≠ 0 ∨ β ≠ 0

namespace Side

/-- The value at a point. -/
def val (s : Side) (p : Point2D) : ℝ := s.α * p.x + s.β * p.y + s.γ

/-- The other side of the same line. -/
def flip (s : Side) : Side := ⟨-s.α, -s.β, -s.γ, by simpa using s.ne⟩

theorem val_flip (s : Side) (p : Point2D) : s.flip.val p = -s.val p := by
  simp only [val, flip]; ring

/-- Where the edge from `a` to `b` crosses the line. -/
noncomputable def cross (s : Side) (a b : Point2D) : Point2D :=
  Point2D.mk (a.x + s.val a / (s.val a - s.val b) * (b.x - a.x))
    (a.y + s.val a / (s.val a - s.val b) * (b.y - a.y))

theorem cross_flip (s : Side) (a b : Point2D) : s.flip.cross a b = s.cross a b := by
  have h : -s.val a / (-s.val a - -s.val b) = s.val a / (s.val a - s.val b) := by
    rw [show -s.val a - -s.val b = -(s.val a - s.val b) by ring, neg_div_neg_eq]
  simp only [cross, val_flip, h]

/-- The line has a point. -/
theorem exists_val_eq_zero (s : Side) : ∃ w, s.val w = 0 := by
  rcases s.ne with h | h
  · exact ⟨Point2D.mk (-s.γ / s.α) 0, by simp only [val, x_mk, y_mk]; field_simp; ring⟩
  · exact ⟨Point2D.mk 0 (-s.γ / s.β), by simp only [val, x_mk, y_mk]; field_simp; ring⟩

/-- The parameter of the crossing. -/
theorem exists_cross {s : Side} {a b : Point2D}
    (h : (0 ≤ s.val a ∧ s.val b < 0) ∨ (s.val a < 0 ∧ 0 ≤ s.val b)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (s.cross a b).x = a.x + t * (b.x - a.x) ∧
      (s.cross a b).y = a.y + t * (b.y - a.y) ∧ s.val (s.cross a b) = 0 := by
  have hd : s.val a - s.val b ≠ 0 := by rcases h with h | h <;> intro e <;> linarith [h.1, h.2]
  refine ⟨s.val a / (s.val a - s.val b), ?_, ?_, rfl, rfl, ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg h1 (by linarith)
    · exact div_nonneg_of_nonpos h1.le (by linarith)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [div_le_one_of_neg (by linarith)]; linarith
  · have e : s.val (s.cross a b) =
        s.val a + s.val a / (s.val a - s.val b) * (s.val b - s.val a) := by
      simp only [cross, val, x_mk, y_mk]; ring
    rw [e]
    field_simp
    ring

end Side

open Classical in
/-- What the edge from `a` to `b` adds to the cut ring: the crossing, if there is one, and `b`, if
it is on the kept side. -/
noncomputable def emit (s : Side) (a b : Point2D) : List Point2D :=
  if 0 ≤ s.val a then (if 0 ≤ s.val b then [b] else [s.cross a b])
  else (if 0 ≤ s.val b then [s.cross a b, b] else [])

/-- The cut of an open line that starts at `a`. -/
noncomputable def clipPath (s : Side) (a : Point2D) : List Point2D → List Point2D
  | [] => []
  | b :: l => emit s a b ++ clipPath s b l

/-- **The cut of a closed ring** by a half-plane. -/
noncomputable def clipRing (s : Side) (l : List Point2D) : List Point2D :=
  if h : l = [] then [] else clipPath s (l.getLast h) l

/-- Every point of the cut is in the closed half-plane. -/
theorem val_nonneg_of_mem_clipPath {s : Side} {a : Point2D} {l : List Point2D} :
    ∀ p ∈ clipPath s a l, 0 ≤ s.val p := by
  induction l generalizing a with
  | nil => simp [clipPath]
  | cons b l ih =>
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · unfold emit at hp
      split_ifs at hp with h1 h2 h2
      · rw [List.mem_singleton.1 hp]; exact h2
      · rw [List.mem_singleton.1 hp]
        obtain ⟨_, _, _, _, _, e⟩ := Side.exists_cross (Or.inl ⟨h1, not_le.1 h2⟩)
        exact e.ge
      · obtain ⟨_, _, _, _, _, e⟩ := Side.exists_cross (Or.inr ⟨not_le.1 h1, h2⟩)
        rcases List.mem_cons.1 hp with rfl | hp
        · exact e.ge
        · rw [List.mem_singleton.1 hp]; exact h2
      · simp at hp
    · exact ih p hp

theorem val_nonneg_of_mem_clipRing {s : Side} {l : List Point2D} :
    ∀ p ∈ clipRing s l, 0 ≤ s.val p := by
  unfold clipRing
  split_ifs
  · simp
  · exact val_nonneg_of_mem_clipPath

section Balance

variable {M : Type*} [AddCommGroup M] {g : Point2D → Point2D → M} {s : Side}

open Classical in
/-- What an edge contributes to the cut ring, the steps along the line shared out between their
two ends by a potential `φ`. -/
noncomputable def share (g : Point2D → Point2D → M) (φ : Point2D → M) (s : Side)
    (a b : Point2D) : M :=
  if 0 ≤ s.val a then (if 0 ≤ s.val b then g a b else g a (s.cross a b) - φ (s.cross a b))
  else (if 0 ≤ s.val b then φ (s.cross a b) + g (s.cross a b) b else 0)

/-- The last point added is the vertex itself on the kept side, and on the line otherwise. -/
def Follows (s : Side) (z a : Point2D) : Prop :=
  (0 ≤ s.val a → z = a) ∧ (s.val a < 0 → s.val z = 0)

open Classical in
/-- The potential of the last point, when it is on the line. -/
noncomputable def debt (φ : Point2D → M) (s : Side) (z a : Point2D) : M :=
  if 0 ≤ s.val a then 0 else φ z

theorem pathSum_clipPath {φ : Point2D → M}
    (hφ : ∀ p q, s.val p = 0 → s.val q = 0 → g p q = φ q - φ p) (l : List Point2D) :
    ∀ z a, Follows s z a →
      Follows s ((z :: clipPath s a l).getLast (by simp)) ((a :: l).getLast (by simp)) ∧
      pathSum g z (clipPath s a l) = pathSum (share g φ s) a l +
        debt φ s ((z :: clipPath s a l).getLast (by simp)) ((a :: l).getLast (by simp)) -
          debt φ s z a := by
  induction l with
  | nil => intro z a h; exact ⟨h, by simp [clipPath, pathSum]⟩
  | cons b l ih =>
    intro z a h
    have step : ∀ (e : List Point2D), emit s a b = e →
        Follows s ((z :: e).getLast (by simp)) b →
        pathSum g z e = share g φ s a b + debt φ s ((z :: e).getLast (by simp)) b - debt φ s z a →
        Follows s ((z :: clipPath s a (b :: l)).getLast (by simp))
            ((a :: b :: l).getLast (by simp)) ∧
          pathSum g z (clipPath s a (b :: l)) = pathSum (share g φ s) a (b :: l) +
            debt φ s ((z :: clipPath s a (b :: l)).getLast (by simp))
              ((a :: b :: l).getLast (by simp)) - debt φ s z a := by
      intro e he hf hs
      obtain ⟨h1, h2⟩ := ih _ _ hf
      have hl : (z :: clipPath s a (b :: l)).getLast (by simp) =
          ((z :: e).getLast (by simp) :: clipPath s b l).getLast (by simp) := by
        rcases hc : clipPath s b l with _ | ⟨c, l'⟩
        · simp [clipPath, he, hc]
        · simp [clipPath, he, hc]
      have hl2 : (a :: b :: l).getLast (by simp) = (b :: l).getLast (by simp) :=
        List.getLast_cons (by simp)
      rw [hl, hl2]
      refine ⟨h1, ?_⟩
      rw [clipPath, he, pathSum_append, h2, hs, pathSum]
      abel
    by_cases ha : 0 ≤ s.val a <;> by_cases hb : 0 ≤ s.val b
    · refine step [b] (by simp [emit, ha, hb]) ⟨fun _ => rfl, fun h => absurd hb (not_le.2 h)⟩ ?_
      simp [pathSum, share, debt, ha, hb, h.1 ha]
    · obtain ⟨_, _, _, _, _, e⟩ := Side.exists_cross (Or.inl ⟨ha, not_le.1 hb⟩)
      refine step [s.cross a b] (by simp [emit, ha, hb]) ⟨fun h => absurd h hb, fun _ => e⟩ ?_
      simp [pathSum, share, debt, ha, hb, h.1 ha]
    · obtain ⟨_, _, _, _, _, e⟩ := Side.exists_cross (Or.inr ⟨not_le.1 ha, hb⟩)
      refine step [s.cross a b, b] (by simp [emit, ha, hb])
        ⟨fun _ => rfl, fun h => absurd hb (not_le.2 h)⟩ ?_
      simp only [pathSum, share, debt, ha, hb, ite_true, ite_false, hφ _ _ (h.2 (not_le.1 ha)) e]
      abel
    · refine step [] (by simp [emit, ha, hb])
        ⟨fun h => absurd h hb, fun _ => h.2 (not_le.1 ha)⟩ ?_
      simp [pathSum, share, debt, ha, hb]

/-- **The sum around the cut ring**, edge by edge of the ring. -/
theorem ringSum_clipRing {φ : Point2D → M}
    (hφ : ∀ p q, s.val p = 0 → s.val q = 0 → g p q = φ q - φ p) (l : List Point2D) :
    ringSum g (clipRing s l) = ringSum (share g φ s) l := by
  by_cases hl : l = []
  · subst hl; simp [clipRing, ringSum]
  set v := l.getLast hl with hv
  have hc : clipRing s l = clipPath s v l := by rw [clipRing, dite_eq_right hl]
  have hlast : (v :: l).getLast (by simp) = v := by rw [List.getLast_cons hl]
  -- The invariant holds at the end of a walk from any point it holds at.
  have hz : ∃ z, Follows s z v := by
    by_cases h : 0 ≤ s.val v
    · exact ⟨v, fun _ => rfl, fun h' => absurd h (not_le.2 h')⟩
    · obtain ⟨w, hw⟩ := s.exists_val_eq_zero
      exact ⟨w, fun h' => absurd h' h, fun _ => hw⟩
  obtain ⟨z, hz⟩ := hz
  obtain ⟨h1, _⟩ := pathSum_clipPath hφ l z v hz
  rw [hlast] at h1
  rw [hc, ringSum, ringSum, dite_eq_right hl]
  split_ifs with he
  · obtain ⟨_, h2⟩ := pathSum_clipPath hφ l z v hz
    simp only [he, hlast, List.getLast_singleton, pathSum, add_sub_cancel_right] at h2
    exact h2
  · rw [List.getLast_cons he] at h1
    obtain ⟨_, h2⟩ := pathSum_clipPath hφ l _ v h1
    rw [h2, hlast, List.getLast_cons he, ← hv]
    abel

/-- Two sums that differ by a potential agree around a ring. -/
theorem ringSum_congr_potential {g h : Point2D → Point2D → M} {ψ : Point2D → M}
    {l : List Point2D} (H : ∀ a ∈ l, ∀ b ∈ l, g a b = h a b + ψ b - ψ a) :
    ringSum g l = ringSum h l := by
  have key : ∀ (m : List Point2D) (z : Point2D), z ∈ l → (∀ a ∈ m, a ∈ l) →
      pathSum g z m = pathSum h z m + ψ ((z :: m).getLast (by simp)) - ψ z := by
    intro m
    induction m with
    | nil => intro z _ _; simp [pathSum]
    | cons b m ih =>
      intro z hz hm
      have hb := hm b List.mem_cons_self
      rw [pathSum, pathSum, H z hz b hb, ih b hb fun a ha => hm a (List.mem_cons_of_mem _ ha),
        List.getLast_cons (a := z) (List.cons_ne_nil b m)]
      abel
  unfold ringSum
  split_ifs with hl
  · rfl
  · rw [key l _ (List.getLast_mem hl) fun a ha => ha, List.getLast_cons hl]
    abel

end Balance

/-! ## Winding numbers -/

/-- Seen from a point of the open half-plane, an edge on the other side counts by its ends only. -/
theorem exists_potential {s : Side} {p : Point2D} (hp : 0 < s.val p) :
    ∃ φ : Point2D → ℤ, ∀ a b, s.val a ≤ 0 → s.val b ≤ 0 →
      edgeContribution p a b = φ b - φ a := by
  have key : ∀ a b : Point2D, (b.y - p.y) * s.val a + (p.y - a.y) * s.val b =
      (b.y - a.y) * s.val p + s.α * orient a b p := fun a b => by
    simp only [Side.val, orient_def]; ring
  have up : ∀ a b, s.val a ≤ 0 → s.val b ≤ 0 → a.y ≤ p.y → p.y < b.y →
      s.α * orient a b p < 0 := fun a b ha hb h1 h2 => by
    have := key a b
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha (by linarith : p.y - b.y ≤ 0),
      mul_nonneg_of_nonpos_of_nonpos hb (by linarith : a.y - p.y ≤ 0),
      mul_pos (by linarith : 0 < b.y - a.y) hp]
  rcases lt_or_ge s.α 0 with hα | hα
  · refine ⟨fun v => -atOrBelow p v, fun a b ha hb => ?_⟩
    dsimp only
    rcases le_or_gt a.y p.y with h1 | h1 <;> rcases le_or_gt b.y p.y with h2 | h2
    · rw [edgeContribution_of_below h1 h2, atOrBelow_of_le h1, atOrBelow_of_le h2]; rfl
    · have h := up a b ha hb h1 h2
      rw [edgeContribution_of_up h1 h2, ite_eq_left (by nlinarith), atOrBelow_of_le h1,
        atOrBelow_of_lt h2]
      rfl
    · have h := up b a hb ha h2 h1
      rw [← neg_eq_iff_eq_neg.2 (edgeContribution_swap p a b), edgeContribution_of_up h2 h1,
        ite_eq_left (by nlinarith), atOrBelow_of_le h2, atOrBelow_of_lt h1]
      rfl
    · rw [edgeContribution_of_above h1 h2, atOrBelow_of_lt h1, atOrBelow_of_lt h2]; rfl
  · refine ⟨fun _ => 0, fun a b ha hb => ?_⟩
    rw [sub_zero]
    rcases le_or_gt a.y p.y with h1 | h1 <;> rcases le_or_gt b.y p.y with h2 | h2
    · exact edgeContribution_of_below h1 h2
    · have h := up a b ha hb h1 h2
      rw [edgeContribution_of_up h1 h2, ite_eq_right fun h' => ?_]
      nlinarith [mul_nonneg hα h'.le]
    · have h := up b a hb ha h2 h1
      rw [← neg_eq_iff_eq_neg.2 (edgeContribution_swap p a b), edgeContribution_of_up h2 h1,
        ite_eq_right fun h' => ?_, neg_zero]
      nlinarith [mul_nonneg hα h'.le]
    · exact edgeContribution_of_above h1 h2

/-- An edge counts as its two parts. -/
theorem edgeContribution_split {p a b c : Point2D} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : c.x = a.x + t * (b.x - a.x)) (hy : c.y = a.y + t * (b.y - a.y)) :
    edgeContribution p a b = edgeContribution p a c + edgeContribution p c b := by
  have up : ∀ {a b : Point2D} {t : ℝ}, 0 ≤ t → t ≤ 1 → c.x = a.x + t * (b.x - a.x) →
      c.y = a.y + t * (b.y - a.y) → a.y ≤ p.y → p.y < b.y →
      edgeContribution p a b = edgeContribution p a c + edgeContribution p c b := by
    intro a b t h0 h1 hx hy ha hb
    have o1 : orient a c p = t * orient a b p := by simp only [orient_def, hx, hy]; ring
    have o2 : orient c b p = (1 - t) * orient a b p := by simp only [orient_def, hx, hy]; ring
    rw [edgeContribution_of_up ha hb]
    rcases le_or_gt c.y p.y with hc | hc
    · have ht : 0 < 1 - t := by
        rcases h1.lt_or_eq with h | h
        · linarith
        · rw [h] at hy; linarith
      rw [edgeContribution_of_below ha hc, edgeContribution_of_up hc hb, o2, zero_add]
      simp only [mul_pos_iff_of_pos_left ht]
    · have ht : 0 < t := by
        rcases h0.lt_or_eq with h | h
        · exact h
        · rw [← h] at hy; linarith
      rw [edgeContribution_of_above hc hb, edgeContribution_of_up ha hc, o1, add_zero]
      simp only [mul_pos_iff_of_pos_left ht]
  rcases le_or_gt a.y p.y with ha | ha <;> rcases le_or_gt b.y p.y with hb | hb
  · have hc : c.y ≤ p.y := by nlinarith
    rw [edgeContribution_of_below ha hb, edgeContribution_of_below ha hc,
      edgeContribution_of_below hc hb, add_zero]
  · exact up h0 h1 hx hy ha hb
  · have h := up (a := b) (b := a) (t := 1 - t) (by linarith) (by linarith)
      (by rw [hx]; ring) (by rw [hy]; ring) hb ha
    have e1 := edgeContribution_swap p a b
    have e2 := edgeContribution_swap p a c
    have e3 := edgeContribution_swap p c b
    omega
  · have hc : p.y < c.y := by
      rcases h0.lt_or_eq with h | h
      · nlinarith [mul_pos h (by linarith : 0 < b.y - p.y)]
      · rw [hy, ← h]; linarith
    rw [edgeContribution_of_above ha hb, edgeContribution_of_above ha hc,
      edgeContribution_of_above hc hb, add_zero]

theorem windingNumber_ofList (l : List Point2D) (p : Point2D) :
    (RawPolygon.ofList l).windingNumber p = ringSum (edgeContribution p) l :=
  (ringSum_eq _ l).symm

/-- **Cutting any ring by a half-plane.**  Off the line, the cut ring winds around a point as the
ring does on the kept side, and not at all on the other side. -/
theorem windingNumber_clipRing (s : Side) (l : List Point2D) {p : Point2D} (hp : s.val p ≠ 0) :
    (RawPolygon.ofList (clipRing s l)).windingNumber p =
      if 0 < s.val p then (RawPolygon.ofList l).windingNumber p else 0 := by
  classical
  rw [windingNumber_ofList, windingNumber_ofList]
  split_ifs with h
  · obtain ⟨φ, hφ⟩ := exists_potential h
    rw [ringSum_clipRing (φ := φ) fun a b ha hb => hφ a b ha.le hb.le]
    refine ringSum_congr_potential (ψ := fun v => if 0 ≤ s.val v then 0 else -φ v)
      fun a _ b _ => ?_
    unfold share
    by_cases ha : 0 ≤ s.val a <;> by_cases hb : 0 ≤ s.val b <;> simp only [ha, hb, ite_true, ite_false]
    · ring
    · obtain ⟨t, h0, h1, hx, hy, e⟩ := Side.exists_cross (Or.inl ⟨ha, not_le.1 hb⟩)
      rw [edgeContribution_split h0 h1 hx hy, hφ _ _ e.le (not_le.1 hb).le]
      ring
    · obtain ⟨t, h0, h1, hx, hy, e⟩ := Side.exists_cross (Or.inr ⟨not_le.1 ha, hb⟩)
      rw [edgeContribution_split h0 h1 hx hy, hφ _ _ (not_le.1 ha).le e.le]
      ring
    · rw [hφ _ _ (not_le.1 ha).le (not_le.1 hb).le]
      ring
  · have h' : 0 < s.flip.val p := by
      rw [Side.val_flip]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hp)
    obtain ⟨φ, hφ⟩ := exists_potential h'
    have hv : ∀ q ∈ clipRing s l, s.flip.val q ≤ 0 := fun q hq => by
      rw [Side.val_flip]
      exact neg_nonpos.2 (val_nonneg_of_mem_clipRing q hq)
    rw [ringSum_congr_potential (h := fun _ _ => 0) (ψ := φ) fun a ha b hb => by
      rw [hφ a b (hv a ha) (hv b hb)]; ring]
    have : ∀ (m : List Point2D) z, pathSum (fun _ _ => (0 : ℤ)) z m = 0 := by
      intro m
      induction m with
      | nil => intro z; rfl
      | cons b m ih => intro z; rw [pathSum, ih, add_zero]
    unfold ringSum
    split_ifs
    · rfl
    · exact this _ _

/-- The cut by several half-planes, one after the other. -/
noncomputable def clipRings (ss : List Side) (l : List Point2D) : List Point2D :=
  ss.foldl (fun l s => clipRing s l) l

open Classical in
/-- **Cutting by several half-planes**, for instance by the four sides of a tile. -/
theorem windingNumber_clipRings (ss : List Side) (l : List Point2D) {p : Point2D}
    (hp : ∀ s ∈ ss, s.val p ≠ 0) :
    (RawPolygon.ofList (clipRings ss l)).windingNumber p =
      if ∀ s ∈ ss, 0 < s.val p then (RawPolygon.ofList l).windingNumber p else 0 := by
  induction ss generalizing l with
  | nil => simp [clipRings]
  | cons s ss ih =>
    have h := ih (clipRing s l) fun t ht => hp t (List.mem_cons_of_mem _ ht)
    rw [show clipRings (s :: ss) l = clipRings ss (clipRing s l) from rfl, h,
      windingNumber_clipRing s l (hp s List.mem_cons_self)]
    by_cases h1 : 0 < s.val p <;> by_cases h2 : ∀ t ∈ ss, 0 < t.val p <;>
      simp [h1, h2]

/-- **The order does not matter**: strips first and tiles later, or all four sides at once. -/
theorem windingNumber_clipRings_perm {ss ss' : List Side} (h : ss.Perm ss') (l : List Point2D)
    {p : Point2D} (hp : ∀ s ∈ ss, s.val p ≠ 0) :
    (RawPolygon.ofList (clipRings ss l)).windingNumber p =
      (RawPolygon.ofList (clipRings ss' l)).windingNumber p := by
  classical
  rw [windingNumber_clipRings ss l hp,
    windingNumber_clipRings ss' l fun s hs => hp s (h.mem_iff.2 hs)]
  simp only [h.mem_iff]

/-! ## Areas -/

/-- Along a line, the cross product depends on the ends only. -/
theorem cross_on_line (s : Side) {p q : Point2D} (hp : s.val p = 0) (hq : s.val q = 0) :
    cross p q = -s.γ * (s.α * q.y - s.β * q.x) / (s.α ^ 2 + s.β ^ 2) -
      -s.γ * (s.α * p.y - s.β * p.x) / (s.α ^ 2 + s.β ^ 2) := by
  have hN : s.α ^ 2 + s.β ^ 2 ≠ 0 := by
    rcases s.ne with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg s.β]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg s.α]
  have hγ : s.γ = -(s.α * p.x + s.β * p.y) := by simp only [Side.val] at hp; linarith
  have hγ' : s.α * q.x + s.β * q.y = s.α * p.x + s.β * p.y := by
    simp only [Side.val] at hp hq; linarith
  rw [← sub_div, eq_div_iff hN, hγ]
  simp only [cross]
  linear_combination (s.β * p.x - s.α * p.y) * hγ'

theorem signedArea2_ofList (l : List Point2D) :
    (RawPolygon.ofList l).signedArea2 = ringSum cross l := (ringSum_eq _ l).symm

/-- Sums around a ring add up. -/
theorem ringSum_add {M : Type*} [AddCommGroup M] (g h : Point2D → Point2D → M)
    (l : List Point2D) : ringSum g l + ringSum h l = ringSum (fun a b => g a b + h a b) l := by
  have key : ∀ (m : List Point2D) z,
      pathSum g z m + pathSum h z m = pathSum (fun a b => g a b + h a b) z m := by
    intro m
    induction m with
    | nil => intro z; simp [pathSum]
    | cons b m ih => intro z; simp only [pathSum]; rw [← ih]; abel
  unfold ringSum
  split_ifs
  · simp
  · exact key _ _

/-- **No area is lost or gained**: the parts of any ring on the two sides of a line have together
the signed area of the ring. -/
theorem signedArea2_clipRing_add (s : Side) (l : List Point2D) :
    (RawPolygon.ofList (clipRing s l)).signedArea2 +
      (RawPolygon.ofList (clipRing s.flip l)).signedArea2 = (RawPolygon.ofList l).signedArea2 := by
  classical
  set φ : Point2D → ℝ := fun v => -s.γ * (s.α * v.y - s.β * v.x) / (s.α ^ 2 + s.β ^ 2) with hφd
  have hφ : ∀ p q, s.val p = 0 → s.val q = 0 → cross p q = φ q - φ p := fun p q hp hq =>
    cross_on_line s hp hq
  have hflip : ∀ v, s.flip.val v = 0 ↔ s.val v = 0 := fun v => by rw [Side.val_flip, neg_eq_zero]
  rw [signedArea2_ofList, signedArea2_ofList, signedArea2_ofList, ringSum_clipRing hφ,
    ringSum_clipRing (φ := φ) fun p q hp hq => hφ p q ((hflip p).1 hp) ((hflip q).1 hq),
    ringSum_add]
  refine ringSum_congr_potential (ψ := fun v => if s.val v = 0 then φ v else 0)
    fun a _ b _ => ?_
  have split : ∀ t : ℝ, (s.cross a b).x = a.x + t * (b.x - a.x) →
      (s.cross a b).y = a.y + t * (b.y - a.y) →
      cross a (s.cross a b) + cross (s.cross a b) b = cross a b := fun t hx hy => by
    simp only [cross, hx, hy]; ring
  have at_a : s.val a = 0 → s.cross a b = a := fun h => by
    ext <;> simp [Side.cross, h]
  have at_b : s.val b = 0 → s.val a ≠ 0 → s.cross a b = b := fun h h' => by
    ext <;> simp [Side.cross, h, h']
  unfold share
  simp only [Side.cross_flip, Side.val_flip, neg_nonneg]
  rcases lt_trichotomy (s.val a) 0 with ha | ha | ha <;>
    rcases lt_trichotomy (s.val b) 0 with hb | hb | hb
  · simp [ha.not_ge, hb.not_ge, ha.le, hb.le, ha.ne, hb.ne]
  · simp [ha.not_ge, ha.le, ha.ne, hb, at_b hb ha.ne]; ring
  · obtain ⟨t, _, _, hx, hy, _⟩ := Side.exists_cross (Or.inr ⟨ha, hb.le⟩)
    simp only [ha.not_ge, hb.not_ge, ha.le, hb.le, ha.ne, hb.ne', ite_true, ite_false]
    linarith [split t hx hy]
  · simp [hb.not_ge, hb.le, hb.ne, ha, at_a ha]; ring
  · simp [ha, hb, hφ a b ha hb]; ring
  · simp [hb.not_ge, hb.le, hb.ne', ha, at_a ha]; ring
  · obtain ⟨t, _, _, hx, hy, _⟩ := Side.exists_cross (Or.inl ⟨ha.le, hb⟩)
    simp only [ha.not_ge, hb.not_ge, ha.le, hb.le, ha.ne', hb.ne, ite_true, ite_false]
    linarith [split t hx hy]
  · simp [ha.not_ge, ha.le, hb, ha.ne', at_b hb ha.ne']
  · simp [ha.not_ge, hb.not_ge, ha.le, hb.le, ha.ne', hb.ne']

/-! ## A ring that crosses itself -/

/-- The right half-plane. -/
noncomputable def rightSide : Side := ⟨1, 0, 0, Or.inl one_ne_zero⟩

/-- A ring in the shape of a bow tie. -/
noncomputable def bowTie : List Point2D := [mk (-1) (-1), mk (-1) 1, mk 1 (-1), mk 1 1]

/-- **A piece can be larger than the whole.**  The lobes of the bow tie turn in opposite ways and
its signed area is `0`; its right half has the area `1`. -/
theorem signedArea_piece_gt :
    (RawPolygon.ofList bowTie).signedArea2 = 0 ∧
      (RawPolygon.ofList (clipRing rightSide bowTie)).signedArea2 = 2 := by
  have h : ¬ (1 : ℝ) ≤ 0 := by norm_num
  constructor
  · rw [signedArea2_ofList]
    norm_num [ringSum, pathSum, bowTie, cross]
  · rw [signedArea2_ofList]
    norm_num [ringSum, pathSum, bowTie, cross, clipRing, clipPath, emit, rightSide, Side.val,
      Side.cross, h]

/-! ## Where no ring runs -/

/-- **One point decides for a whole tile.**  In a convex set that the ring does not meet, the
winding number is the same everywhere. -/
theorem windingNumber_const_of_convex (P : RawPolygon) {C : Set Point2D} (hC : Convex ℝ C)
    (h : ∀ p ∈ C, ¬ P.OnBoundary p) {p q : Point2D} (hp : p ∈ C) (hq : q ∈ C) :
    P.windingNumber p = P.windingNumber q :=
  P.windingNumber_eq_of_isPreconnected hC.isPreconnected h hp hq

end ComputationalGeometry
