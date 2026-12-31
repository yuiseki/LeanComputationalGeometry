import LeanComputationalGeometry.ClipRing
import LeanComputationalGeometry.Polygon.WindingArea

/-!
# Closing the pieces of a cut ring along the edge of a rectangle

Another way to cut a ring to a rectangle keeps the chains of it that lie inside, and joins the end
of each to the start of another by walking along the edge.  The rings then have to be compared with
the ring that was cut.  Outside, that ring goes from the end of a chain to a start on ways of its
own, so there are two ways to close the same chains, and both stay out of the inside.

* `Chains.exists_turns`: **the two differ by a whole number of turns around all of the inside**, for
  any convex set, any number of rings, crossing themselves or not, and any choice of the next start.
* `eq_of_eq_at`: so one point inside decides whether everything is filled rightly.
* `eq_of_zero_one`: if the ring winds at most once around every point inside, and the closed rings
  wind `0` times around one point and once around another, then everything is filled rightly.
* `totalArea2_eq`, `turns_eq_zero`: **the area tells the turns**: compared with the ring cut by
  half-planes (`clipRings`), the area is off by exactly that many rectangles.

That walking to the *next* start leaves no turn too many for a ring that does not cross itself is
not proved here.
-/

namespace ComputationalGeometry

open Point2D

/-- Two points at heights between those of `p` and `q`, on different sides of the line through
them: the segment between the two meets the one from `p` to `q`. -/
theorem exists_common_of_sides {p q x y : Point2D} (hpq : p.y < q.y)
    (hx : p.y ≤ x.y ∧ x.y ≤ q.y) (hy : p.y ≤ y.y ∧ y.y ≤ q.y)
    (h : orient p q x < 0 ∧ 0 ≤ orient p q y) :
    ∃ z ∈ segment ℝ x y, z ∈ segment ℝ p q := by
  obtain ⟨h1, h2⟩ := h
  have hd : 0 < orient p q y - orient p q x := by linarith
  set t := -orient p q x / (orient p q y - orient p q x) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have t1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have e : t * (orient p q y - orient p q x) = -orient p q x := div_mul_cancel₀ _ hd.ne'
  refine ⟨AffineMap.lineMap x y t, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]; exact ⟨t, ⟨t0, t1⟩, rfl⟩
  · have ex : (AffineMap.lineMap x y t : Point2D).x = x.x + t * (y.x - x.x) := by
      simp [AffineMap.lineMap_apply]; ring
    have ey : (AffineMap.lineMap x y t : Point2D).y = x.y + t * (y.y - x.y) := by
      simp [AffineMap.lineMap_apply]; ring
    refine mem_segment_of_orient_eq_zero ?_ hpq.ne ?_
    · simp only [orient_def] at e ⊢
      rw [ex, ey]; linear_combination e
    · rw [Set.uIcc_of_le hpq.le, ey]
      constructor <;> nlinarith

/-- The point of an edge at a height between those of its ends. -/
theorem exists_at_height {a b : Point2D} {h : ℝ} (ha : a.y ≤ h) (hb : h < b.y) :
    ∃ x ∈ segment ℝ a b, x.y = h ∧ ∀ p : Point2D, p.y = h →
      (0 < orient a b p ↔ p.x < x.x) := by
  have hd : 0 < b.y - a.y := by linarith
  set t := (h - a.y) / (b.y - a.y) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have t1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have e : t * (b.y - a.y) = h - a.y := div_mul_cancel₀ _ hd.ne'
  have ex : (AffineMap.lineMap a b t : Point2D).x = a.x + t * (b.x - a.x) := by
    simp [AffineMap.lineMap_apply]; ring
  have ey : (AffineMap.lineMap a b t : Point2D).y = a.y + t * (b.y - a.y) := by
    simp [AffineMap.lineMap_apply]; ring
  refine ⟨AffineMap.lineMap a b t, ?_, by rw [ey]; linarith, fun p hp => ?_⟩
  · rw [segment_eq_image_lineMap]; exact ⟨t, ⟨t0, t1⟩, rfl⟩
  · have : orient a b p = (b.y - a.y) * (a.x + t * (b.x - a.x) - p.x) := by
      simp only [orient_def, hp]; linear_combination -(b.x - a.x) * e
    rw [this, ex, mul_pos_iff_of_pos_left hd, sub_pos]

/-- **Between two points of view, an edge that does not pass between them counts as a difference of
its ends.** -/
theorem exists_pair_potential (p q : Point2D) :
    ∃ φ : Point2D → ℤ, ∀ a b, Disjoint (segment ℝ a b) (segment ℝ p q) →
      edgeContribution p a b - edgeContribution q a b = φ b - φ a := by
  -- It is enough to look at edges that go up, and at `p` not above `q`.
  wlog hpq : p.y ≤ q.y generalizing p q
  · obtain ⟨φ, h⟩ := this q p (le_of_not_ge hpq)
    refine ⟨fun v => -φ v, fun a b hd => ?_⟩
    have := h a b (by rwa [segment_symm ℝ q p])
    dsimp only; linarith
  suffices H : ∃ φ : Point2D → ℤ, ∀ a b, a.y ≤ b.y → Disjoint (segment ℝ a b) (segment ℝ p q) →
      edgeContribution p a b - edgeContribution q a b = φ b - φ a by
    obtain ⟨φ, h⟩ := H
    refine ⟨φ, fun a b hd => ?_⟩
    rcases le_total a.y b.y with hab | hab
    · exact h a b hab hd
    · have := h b a hab (by rwa [segment_symm ℝ b a])
      rw [edgeContribution_swap p a b, edgeContribution_swap q a b] at this
      linarith
  have sub : ∀ {a b x y : Point2D}, x ∈ segment ℝ a b → y ∈ segment ℝ a b →
      segment ℝ x y ⊆ segment ℝ a b := fun hx hy => (convex_segment _ _).segment_subset hx hy
  rcases hpq.eq_or_lt with hpq | hpq
  · refine ⟨fun _ => 0, fun a b hab hd => ?_⟩
    rcases le_or_gt a.y p.y with h1 | h1 <;> rcases le_or_gt b.y p.y with h2 | h2
    · rw [edgeContribution_of_below h1 h2, edgeContribution_of_below (hpq ▸ h1) (hpq ▸ h2)]
    · obtain ⟨x, hx, hy, hs⟩ := exists_at_height h1 h2
      rw [edgeContribution_of_up h1 h2, edgeContribution_of_up (hpq ▸ h1) (hpq ▸ h2)]
      have hn : x ∉ segment ℝ p q := fun h => Set.disjoint_left.1 hd hx h
      have := hs p rfl
      have := hs q hpq.symm
      have h0 := lt_x_iff_of_horizontal hy.symm (hpq.symm.trans hy.symm) hn
      have hp := x_ne_of_y_eq hy.symm (ne_of_not_mem_segment_left hn)
      have hq := x_ne_of_y_eq (hpq.symm.trans hy.symm) (ne_of_not_mem_segment_right hn)
      have h3 : p.x < x.x ↔ q.x < x.x := by
        rw [← not_le, ← not_le, hp.le_iff_lt, hq.le_iff_lt, h0]
      simp only [*, sub_self]
    · linarith
    · rw [edgeContribution_of_above h1 h2, edgeContribution_of_above (hpq ▸ h1) (hpq ▸ h2)]
  · classical
    refine ⟨fun v => if p.y < v.y ∧ v.y ≤ q.y ∧ orient p q v < 0 then 1 else 0,
      fun a b hab hd => ?_⟩
    -- Two points of the edge at heights between those of `p` and `q` are on the same side.
    have same : ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ a b, p.y ≤ x.y → x.y ≤ q.y → p.y ≤ y.y →
        y.y ≤ q.y → (orient p q x < 0 ↔ orient p q y < 0) := by
      have one : ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ a b, p.y ≤ x.y → x.y ≤ q.y → p.y ≤ y.y →
          y.y ≤ q.y → orient p q x < 0 → orient p q y < 0 := by
        intro x hx y hy h1 h2 h3 h4 h
        by_contra h'
        obtain ⟨z, hz, hz'⟩ := exists_common_of_sides hpq ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h, not_lt.1 h'⟩
        exact Set.disjoint_left.1 hd (sub hx hy hz) hz'
      exact fun x hx y hy h1 h2 h3 h4 => ⟨one x hx y hy h1 h2 h3 h4, one y hy x hx h3 h4 h1 h2⟩
    have atp : ∀ x : Point2D, x.y = p.y → (orient p q x < 0 ↔ p.x < x.x) := fun x h => by
      have : orient p q x = -((q.y - p.y) * (x.x - p.x)) := by simp only [orient_def, h]; ring
      rw [this, neg_lt_zero, mul_pos_iff_of_pos_left (by linarith), sub_pos]
    have atq : ∀ x : Point2D, x.y = q.y → (orient p q x < 0 ↔ q.x < x.x) := fun x h => by
      have : orient p q x = -((q.y - p.y) * (x.x - q.x)) := by simp only [orient_def, h]; ring
      rw [this, neg_lt_zero, mul_pos_iff_of_pos_left (by linarith), sub_pos]
    have ma := left_mem_segment ℝ a b
    have mb := right_mem_segment ℝ a b
    dsimp only
    rcases le_or_gt b.y p.y with b1 | b1
    · rw [edgeContribution_of_below (hab.trans b1) b1,
        edgeContribution_of_below (by linarith) (by linarith)]
      simp [b1.not_gt, (hab.trans b1).not_gt]
    rcases lt_or_ge q.y a.y with a3 | a3
    · rw [edgeContribution_of_above (by linarith) b1, edgeContribution_of_above a3 (by linarith)]
      simp [a3.not_ge, (a3.trans_le hab).not_ge]
    rcases le_or_gt a.y p.y with a1 | a1 <;> rcases le_or_gt b.y q.y with b2 | b2
    · obtain ⟨x, hx, hy, hs⟩ := exists_at_height a1 b1
      rw [edgeContribution_of_up a1 b1, edgeContribution_of_below (by linarith) b2]
      simp only [a1.not_gt, b1, b2, true_and, false_and, ite_false, sub_zero]
      simp only [hs p rfl, ← atp x hy, same x hx b mb hy.ge (by linarith) b1.le b2]
    · obtain ⟨x, hx, hy, hs⟩ := exists_at_height a1 b1
      obtain ⟨x', hx', hy', hs'⟩ := exists_at_height (a3) b2
      rw [edgeContribution_of_up a1 b1, edgeContribution_of_up a3 b2]
      have h1 := same x hx x' hx' hy.ge (by linarith) (by linarith) hy'.le
      have h2 := hs p rfl
      have h3 := atp x hy
      have h4 := hs' q rfl
      have h5 := atq x' hy'
      simp only [a1.not_gt, b2.not_ge, false_and, and_false, ite_false, sub_zero]
      rw [sub_eq_zero]
      simp only [h2, h4, ← h3, ← h5, h1]
    · rw [edgeContribution_of_above a1 b1, edgeContribution_of_below a3 b2]
      have := same a ma b mb a1.le a3 b1.le b2
      simp only [a1, a3, b1, b2, true_and, this, sub_self]
    · obtain ⟨x', hx', hy', hs'⟩ := exists_at_height a3 b2
      rw [edgeContribution_of_above a1 b1, edgeContribution_of_up a3 b2]
      have h1 := same a ma x' hx' a1.le a3 (by linarith) hy'.le
      have h4 := hs' q rfl
      have h5 := atq x' hy'
      simp only [a1, a3, b2.not_ge, true_and, false_and, and_false, ite_false]
      simp only [h4, h1, ← h5]

/-! ## Paths that stay out of a convex set -/

/-- No step of the path meets `C`. -/
def Avoids (C : Set Point2D) (z : Point2D) : List Point2D → Prop
  | [] => True
  | a :: l => Disjoint (segment ℝ z a) C ∧ Avoids C a l

/-- A step between two points on or beyond one side stays out of what lies strictly within it: so
does a walk along the edge of a rectangle, corner by corner. -/
theorem disjoint_of_side {C : Set Point2D} (s : Side) (hC : ∀ p ∈ C, 0 < s.val p) {a b : Point2D}
    (ha : s.val a ≤ 0) (hb : s.val b ≤ 0) : Disjoint (segment ℝ a b) C := by
  refine Set.disjoint_left.2 fun x hx hxC => ?_
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hx
  have h := hC _ hxC
  have e : s.val (AffineMap.lineMap a b t) = (1 - t) * s.val a + t * s.val b := by
    simp [Side.val, AffineMap.lineMap_apply]; ring
  rw [e] at h
  nlinarith

theorem exists_path_potential {C : Set Point2D} (hC : Convex ℝ C) {p q : Point2D} (hp : p ∈ C)
    (hq : q ∈ C) : ∃ φ : Point2D → ℤ, ∀ (l : List Point2D) (z : Point2D), Avoids C z l →
      pathSum (edgeContribution p) z l - pathSum (edgeContribution q) z l =
        φ ((z :: l).getLast (by simp)) - φ z := by
  obtain ⟨φ, h⟩ := exists_pair_potential p q
  refine ⟨φ, fun l => ?_⟩
  induction l with
  | nil => intro z _; simp [pathSum]
  | cons a l ih =>
    intro z hz
    have h1 := h z a (hz.1.mono_right (hC.segment_subset hp hq))
    have h2 := ih a hz.2
    rw [pathSum, pathSum, List.getLast_cons (List.cons_ne_nil a l)]
    linarith

/-! ## Rings put together from pieces -/

section Rings

variable {ι : Type*} {M : Type*} [AddCommGroup M]

/-- The pieces of a list follow one another, and the first one follows the last. -/
def Linked (start : ι → Point2D) (piece : ι → List Point2D) (L : List ι) : Prop :=
  ∃ h : L ≠ [], L.IsChain (fun j k => (start j :: piece j).getLast (by simp) = start k) ∧
    (start (L.getLast h) :: piece (L.getLast h)).getLast (by simp) = start (L.head h)

theorem pathSum_flatMap (g : Point2D → Point2D → M) {start : ι → Point2D}
    {piece : ι → List Point2D} : ∀ (L : List ι) (h : L ≠ []),
      L.IsChain (fun j k => (start j :: piece j).getLast (by simp) = start k) →
      pathSum g (start (L.head h)) (L.flatMap piece) =
        (L.map fun k => pathSum g (start k) (piece k)).sum
  | [k], _, _ => by simp
  | j :: k :: L, _, hL => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hL
    have ih := pathSum_flatMap g (k :: L) (by simp) h2
    rw [List.flatMap_cons, pathSum_append, List.map_cons, List.sum_cons, ← ih]
    simp only [List.head_cons, h1]

theorem getLast_flatMap {start : ι → Point2D} {piece : ι → List Point2D}
    (hne : ∀ k, piece k ≠ []) (L : List ι) (h : L ≠ []) (h' : L.flatMap piece ≠ []) :
    (L.flatMap piece).getLast h' =
      (start (L.getLast h) :: piece (L.getLast h)).getLast (by simp) := by
  obtain ⟨L, k, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left h
  simp only [List.concat_eq_append] at h' ⊢
  have e : (L ++ [k]).flatMap piece = L.flatMap piece ++ piece k := by simp
  simp only [e, List.getLast_append_of_ne_nil _ (hne k), List.getLast_append_singleton]
  rw [List.getLast_cons (hne k)]

/-- **The sum around a ring is the sum over its pieces.** -/
theorem ringSum_flatMap (g : Point2D → Point2D → M) {start : ι → Point2D}
    {piece : ι → List Point2D} (hne : ∀ k, piece k ≠ []) {L : List ι} (hL : Linked start piece L) :
    ringSum g (L.flatMap piece) = (L.map fun k => pathSum g (start k) (piece k)).sum := by
  obtain ⟨h, h1, h2⟩ := hL
  have h' : L.flatMap piece ≠ [] := by
    obtain ⟨k, L, rfl⟩ := List.exists_cons_of_ne_nil h
    simp [hne k]
  rw [ringSum, dite_eq_right h', getLast_flatMap (start := start) hne L h h', h2,
    pathSum_flatMap g L h h1]

/-- Around a ring, what the ends of the pieces have is what their starts have. -/
theorem sum_last_eq_sum_start (φ : Point2D → M) {start : ι → Point2D} {piece : ι → List Point2D}
    {L : List ι} (hL : Linked start piece L) :
    (L.map fun k => φ ((start k :: piece k).getLast (by simp))).sum =
      (L.map fun k => φ (start k)).sum := by
  obtain ⟨h, h1, h2⟩ := hL
  have key : ∀ (L : List ι) (h : L ≠ []),
      L.IsChain (fun j k => (start j :: piece j).getLast (by simp) = start k) →
      (L.map fun k => φ ((start k :: piece k).getLast (by simp))).sum + φ (start (L.head h)) =
        (L.map fun k => φ (start k)).sum +
          φ ((start (L.getLast h) :: piece (L.getLast h)).getLast (by simp)) := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons j L ih =>
      intro _ hc
      rcases L with _ | ⟨k, L⟩
      · simp [add_comm]
      · obtain ⟨a, b⟩ := List.isChain_cons_cons.1 hc
        have := ih (by simp) b
        rw [List.map_cons, List.sum_cons, List.map_cons (f := fun k => φ (start k)), List.sum_cons,
          List.getLast_cons (List.cons_ne_nil k L), a]
        simp only [List.head_cons] at this ⊢
        rw [add_right_comm, add_assoc (φ (start j)), ← this]
        abel
  have := key L h h1
  rw [h2] at this
  exact add_right_cancel this

end Rings

/-! ## Two ways to close the same chains -/

/-- The parts of rings inside a set: chains, each with a start, the points after it, and its last
point. -/
structure Chains (ι : Type*) where
  /-- Where a chain comes in. -/
  start : ι → Point2D
  /-- The points after the start, down to where it goes out. -/
  inner : ι → List Point2D
  /-- A chain has more than one point. -/
  ne : ∀ k, inner k ≠ []

namespace Chains

variable {ι : Type*} [Fintype ι] (K : Chains ι)

/-- Where a chain goes out. -/
def stop (k : ι) : Point2D := (K.inner k).getLast (K.ne k)

/-- The rings `Ls`, each a list of chains, use every chain once, where from the end of the chain
`k` the path `out k` leads to the start of the next. -/
def Closes (out : ι → List Point2D) (Ls : List (List ι)) : Prop :=
  Ls.flatten.Nodup ∧ (∀ k, k ∈ Ls.flatten) ∧
    ∀ L ∈ Ls, Linked K.start (fun k => K.inner k ++ out k) L

/-- The rings as lists of points. -/
def rings (out : ι → List Point2D) (Ls : List (List ι)) : List (List Point2D) :=
  Ls.map fun L => L.flatMap fun k => K.inner k ++ out k

/-- How often rings wind around a point, taken together. -/
noncomputable def _root_.ComputationalGeometry.totalWinding (ls : List (List Point2D))
    (p : Point2D) : ℤ := (ls.map fun l => (RawPolygon.ofList l).windingNumber p).sum

variable {K}

theorem sum_flatten {M : Type*} [AddCommGroup M] {out : ι → List Point2D} {Ls : List (List ι)}
    (h : K.Closes out Ls) (f : ι → M) : (Ls.map fun L => (L.map f).sum).sum = ∑ k, f k := by
  classical
  have : (Ls.map fun L => (L.map f).sum).sum = (Ls.flatten.map f).sum := by
    rw [List.map_flatten, List.sum_flatten, List.map_map]; rfl
  rw [this, ← List.sum_toFinset _ h.1]
  exact Finset.sum_congr (by ext k; simpa using h.2.1 k) fun _ _ => rfl

theorem sum_ringSum {M : Type*} [AddCommGroup M] (g : Point2D → Point2D → M)
    {out : ι → List Point2D} {Ls : List (List ι)} (h : K.Closes out Ls) :
    ((K.rings out Ls).map (ringSum g)).sum =
      ∑ k, (pathSum g (K.start k) (K.inner k) + pathSum g (K.stop k) (out k)) := by
  rw [← sum_flatten h, rings, List.map_map]
  refine congrArg _ (List.map_congr_left fun L hL => ?_)
  rw [Function.comp_apply, ringSum_flatMap g (fun k => by simp [K.ne k]) (h.2.2 L hL)]
  refine congrArg _ (List.map_congr_left fun k _ => ?_)
  rw [pathSum_append, List.getLast_cons (K.ne k)]
  rfl

theorem totalWinding_rings {out : ι → List Point2D} {Ls : List (List ι)} (h : K.Closes out Ls)
    (p : Point2D) : totalWinding (K.rings out Ls) p =
      ∑ k, (pathSum (edgeContribution p) (K.start k) (K.inner k) +
        pathSum (edgeContribution p) (K.stop k) (out k)) := by
  rw [← sum_ringSum _ h, totalWinding]
  exact congrArg _ (List.map_congr_left fun l _ => windingNumber_ofList l p)

/-- What the paths outside count, seen from two points of `C`, differs by the same amount however
the chains are closed. -/
theorem totalWinding_sub {C : Set Point2D} (hC : Convex ℝ C) {p q : Point2D} (hp : p ∈ C)
    (hq : q ∈ C) {out out' : ι → List Point2D} {Ls Ls' : List (List ι)} (h : K.Closes out Ls)
    (h' : K.Closes out' Ls') (ho : ∀ k, Avoids C (K.stop k) (out k))
    (ho' : ∀ k, Avoids C (K.stop k) (out' k)) :
    totalWinding (K.rings out Ls) p - totalWinding (K.rings out Ls) q =
      totalWinding (K.rings out' Ls') p - totalWinding (K.rings out' Ls') q := by
  obtain ⟨φ, hφ⟩ := exists_path_potential hC hp hq
  have key : ∀ {out : ι → List Point2D} {Ls : List (List ι)}, K.Closes out Ls →
      (∀ k, Avoids C (K.stop k) (out k)) →
      totalWinding (K.rings out Ls) p - totalWinding (K.rings out Ls) q =
        ∑ k, (pathSum (edgeContribution p) (K.start k) (K.inner k) -
          pathSum (edgeContribution q) (K.start k) (K.inner k)) +
        (∑ k, φ (K.start k) - ∑ k, φ (K.stop k)) := by
    intro out Ls h ho
    have e : ∑ k, φ ((K.stop k :: out k).getLast (by simp)) = ∑ k, φ (K.start k) := by
      rw [← sum_flatten h, ← sum_flatten h]
      refine congrArg _ (List.map_congr_left fun L hL => ?_)
      rw [← sum_last_eq_sum_start φ (h.2.2 L hL)]
      refine congrArg _ (List.map_congr_left fun k _ => congrArg φ ?_)
      rcases eq_or_ne (out k) [] with h0 | h0
      · simp only [h0, List.append_nil, List.getLast_singleton, List.getLast_cons (K.ne k)]
        rfl
      · rw [List.getLast_cons h0, List.getLast_cons (by simp [h0]),
          List.getLast_append_of_ne_nil _ h0]
    rw [totalWinding_rings h, totalWinding_rings h, ← Finset.sum_sub_distrib, ← e,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hφ (out k) (K.stop k) (ho k)
    linarith
  rw [key h ho, key h' ho']

/-- **However the chains are closed outside `C`, the rings differ in `C` by whole turns around all
of it**: the same number of turns for every point. -/
theorem exists_turns {C : Set Point2D} (hC : Convex ℝ C) {out out' : ι → List Point2D}
    {Ls Ls' : List (List ι)} (h : K.Closes out Ls) (h' : K.Closes out' Ls')
    (ho : ∀ k, Avoids C (K.stop k) (out k)) (ho' : ∀ k, Avoids C (K.stop k) (out' k)) :
    ∃ c : ℤ, ∀ p ∈ C, totalWinding (K.rings out' Ls') p = totalWinding (K.rings out Ls) p + c := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨0, fun p hp => absurd hp (Set.notMem_empty p)⟩
  · refine ⟨totalWinding (K.rings out' Ls') q - totalWinding (K.rings out Ls) q, fun p hp => ?_⟩
    have := totalWinding_sub hC hp hq h h' ho ho'
    linarith

end Chains

/-- **One point decides**: rings that differ by whole turns and agree somewhere agree everywhere. -/
theorem eq_of_eq_at {C : Set Point2D} {f g : Point2D → ℤ} {c : ℤ} (h : ∀ p ∈ C, g p = f p + c)
    {q : Point2D} (hq : q ∈ C) (e : g q = f q) : ∀ p ∈ C, g p = f p := fun p hp => by
  have := h q hq
  have := h p hp
  omega

/-- **No turn too many**: if the ring winds at most once around every point, so do the closed
rings, and the closed rings neither fill all of the set nor leave all of it empty, then they fill
exactly what the ring fills. -/
theorem eq_of_zero_one {C : Set Point2D} {f g : Point2D → ℤ} {c : ℤ}
    (h : ∀ p ∈ C, g p = f p + c) (hf : ∀ p ∈ C, 0 ≤ f p ∧ f p ≤ 1)
    {q r : Point2D} (hq : q ∈ C) (hr : r ∈ C) (h0 : g q = 0) (h1 : g r = 1) :
    ∀ p ∈ C, g p = f p := fun p hp => by
  have := h q hq
  have := h r hr
  have := h p hp
  have := hf q hq
  have := hf r hr
  omega

/-! ## The area tells the turns -/

section Area

variable {M : Type*} [AddCommGroup M] {g : Point2D → Point2D → M}

/-- Rings joined into one by going from `z` to each and back. -/
def join (z : Point2D) (ls : List (List Point2D)) : List Point2D :=
  ls.flatMap fun l => l.getLastD z :: (l ++ [z])

theorem ringSum_join (hg : ∀ a b, g b a = -g a b) (h0 : ∀ a, g a a = 0) (z : Point2D)
    (ls : List (List Point2D)) : ringSum g (join z ls) = (ls.map (ringSum g)).sum := by
  rcases eq_or_ne ls [] with rfl | hls
  · simp [join, ringSum]
  have hL : Linked (fun _ => z) (fun l : List Point2D => l.getLastD z :: (l ++ [z])) ls := by
    have e : ∀ l : List Point2D,
        (z :: (l.getLastD z :: (l ++ [z]))).getLast (by simp) = z := fun l => by
      rw [List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_append_singleton]
    refine ⟨hls, ?_, e _⟩
    exact List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a _ _ _ => e a)
  rw [join, ringSum_flatMap g (by simp) hL]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  rw [pathSum, pathSum_append]
  rcases eq_or_ne l [] with rfl | hl
  · simp [pathSum, ringSum, h0]
  · have e : l.getLastD z = l.getLast hl := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hl]; rfl
    rw [ringSum, dite_eq_right hl, e, List.getLast_cons hl]
    simp only [pathSum, add_zero]
    rw [hg z (l.getLast hl)]
    abel

theorem pathSum_reverse (hg : ∀ a b, g b a = -g a b) (l : List Point2D) (z : Point2D) :
    pathSum g ((z :: l).getLast (by simp)) (z :: l).dropLast.reverse = -pathSum g z l := by
  induction l generalizing z with
  | nil => simp [pathSum]
  | cons a l ih =>
    have e : (z :: a :: l).dropLast.reverse = (a :: l).dropLast.reverse ++ [z] := by simp
    have e' : (((a :: l).getLast (by simp)) :: (a :: l).dropLast.reverse).getLast (by simp) = a := by
      have : ((a :: l).getLast (by simp)) :: (a :: l).dropLast.reverse = (a :: l).reverse := by
        conv_rhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil a l)]
        simp
      simp only [this]
      simp
    rw [e, List.getLast_cons (List.cons_ne_nil a l), pathSum_append, ih, e']
    simp only [pathSum, add_zero]
    rw [hg z a]
    abel

theorem ringSum_reverse (hg : ∀ a b, g b a = -g a b) (l : List Point2D) :
    ringSum g l.reverse = -ringSum g l := by
  rcases l with _ | ⟨a, l⟩
  · simp [ringSum]
  have h := pathSum_reverse hg l a
  have e : (a :: l).reverse = ((a :: l).getLast (by simp)) :: (a :: l).dropLast.reverse := by
    conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil a l)]
    simp
  have e' : (a :: l).reverse.getLast (by simp) = a := by simp
  rw [ringSum, dite_eq_right (by simp), e', e, pathSum, h, ringSum, dite_eq_right (by simp), pathSum,
    hg]
  abel

end Area

/-- The shoelace sum of a ring that winds `c` times around the inside of a rectangle and not at all
around the outside. -/
theorem signedArea2_of_winding_rect (P : RawPolygon) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (c : ℤ)
    (hin : ∀ p : Point2D, x₀ < p.x → p.x < x₁ → y₀ < p.y → p.y < y₁ → P.windingNumber p = c)
    (hout : ∀ p : Point2D, p.x < x₀ ∨ x₁ < p.x ∨ p.y < y₀ ∨ y₁ < p.y → P.windingNumber p = 0) :
    P.signedArea2 = 2 * (c * ((x₁ - x₀) * (y₁ - y₀))) := by
  set M := 1 + |x₀| + |x₁| + |y₀| + |y₁| + ∑ i, (|(P.vertex i).x| + |(P.vertex i).y|) with hMd
  have hs : 0 ≤ ∑ i, (|(P.vertex i).x| + |(P.vertex i).y|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hM : ∀ i, |(P.vertex i).x| < M ∧ |(P.vertex i).y| < M := fun i => by
    have := Finset.single_le_sum (f := fun i => |(P.vertex i).x| + |(P.vertex i).y|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    have := abs_nonneg x₀; have := abs_nonneg x₁; have := abs_nonneg y₀; have := abs_nonneg y₁
    constructor <;> linarith [abs_nonneg (P.vertex i).x, abs_nonneg (P.vertex i).y]
  have bx0 : -M < x₀ := by
    linarith [neg_abs_le x₀, abs_nonneg x₀, abs_nonneg x₁, abs_nonneg y₀, abs_nonneg y₁]
  have bx1 : x₁ < M := by
    linarith [le_abs_self x₁, abs_nonneg x₀, abs_nonneg x₁, abs_nonneg y₀, abs_nonneg y₁]
  have by0 : -M < y₀ := by
    linarith [neg_abs_le y₀, abs_nonneg x₀, abs_nonneg x₁, abs_nonneg y₀, abs_nonneg y₁]
  have by1 : y₁ < M := by
    linarith [le_abs_self y₁, abs_nonneg x₀, abs_nonneg x₁, abs_nonneg y₀, abs_nonneg y₁]
  -- A function that is `v` between `u` and `w` and zero beyond.
  have step : ∀ (f : ℝ → ℝ) (u w v : ℝ), -M < u → u < w → w < M → (∀ t, u < t → t < w → f t = v) →
      (∀ t, t < u ∨ w < t → f t = 0) → ∫ t in -M..M, f t = v * (w - u) := by
    intro f u w v h1 h2 h3 hi ho
    have e : ∫ t in -M..M, f t = ∫ t in -M..M, (Set.Ioc u w).indicator (fun _ => v) t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hn : ∀ᵐ t : ℝ, t ≠ u ∧ t ≠ w :=
        (MeasureTheory.Measure.ae_ne MeasureTheory.volume u).and
          (MeasureTheory.Measure.ae_ne MeasureTheory.volume w)
      filter_upwards [hn] with t ht _
      by_cases h : t ∈ Set.Ioc u w
      · rw [Set.indicator_of_mem h, hi t h.1 (lt_of_le_of_ne h.2 ht.2)]
      · rw [Set.indicator_of_notMem h]
        refine ho t ?_
        by_contra h'
        push Not at h'
        exact h ⟨lt_of_le_of_ne h'.1 ht.1.symm, h'.2⟩
    rw [e, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc h1.le h3.le),
      MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le h2.le, smul_eq_mul, mul_comm]
  rw [P.signedArea2_eq_integral hM]
  congr 1
  rw [step _ y₀ y₁ (c * (x₁ - x₀)) by0 hy by1 ?_ ?_]
  · ring
  · intro y h1 h2
    refine step _ x₀ x₁ c bx0 hx bx1 (fun x h3 h4 => ?_) fun x h => ?_
    · rw [hin (Point2D.mk x y) h3 h4 h1 h2]
    · rw [hout (Point2D.mk x y) (h.elim Or.inl fun h => Or.inr (Or.inl h))]; simp
  · intro y h
    have : ∀ x, (P.windingNumber (Point2D.mk x y) : ℝ) = 0 := fun x => by
      rw [hout (Point2D.mk x y) (Or.inr (Or.inr h))]; simp
    simp [this]

/-- The areas of rings, taken together, twice. -/
noncomputable def totalArea2 (ls : List (List Point2D)) : ℝ :=
  (ls.map fun l => (RawPolygon.ofList l).signedArea2).sum

/-- **The area tells the turns.**  Rings that wind around the inside of a rectangle `c` times more
than the ring `l` (cut to the rectangle), and like it not at all around the outside, have an area
larger by exactly `c` rectangles.  So the areas are equal only if nothing is filled wrongly, and
otherwise they differ by a whole rectangle or more. -/
theorem totalArea2_eq (ls : List (List Point2D)) (l : List Point2D) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) (c : ℤ)
    (hin : ∀ p : Point2D, x₀ < p.x → p.x < x₁ → y₀ < p.y → p.y < y₁ →
      totalWinding ls p = (RawPolygon.ofList l).windingNumber p + c)
    (hout : ∀ p : Point2D, p.x < x₀ ∨ x₁ < p.x ∨ p.y < y₀ ∨ y₁ < p.y →
      totalWinding ls p = (RawPolygon.ofList l).windingNumber p) :
    totalArea2 ls = (RawPolygon.ofList l).signedArea2 + 2 * (c * ((x₁ - x₀) * (y₁ - y₀))) := by
  set J := join (Point2D.mk 0 0) (l.reverse :: ls) with hJ
  have hw : ∀ p, (RawPolygon.ofList J).windingNumber p =
      totalWinding ls p - (RawPolygon.ofList l).windingNumber p := fun p => by
    rw [windingNumber_ofList, hJ, ringSum_join (fun a b => edgeContribution_swap p a b)
      (fun a => edgeContribution_of_horizontal rfl), List.map_cons, List.sum_cons,
      ringSum_reverse (fun a b => edgeContribution_swap p a b), windingNumber_ofList, totalWinding]
    simp only [windingNumber_ofList]
    ring
  have ha : (RawPolygon.ofList J).signedArea2 =
      totalArea2 ls - (RawPolygon.ofList l).signedArea2 := by
    have hc : ∀ a b : Point2D, cross b a = -cross a b := fun a b => by simp only [cross]; ring
    have hc0 : ∀ a : Point2D, cross a a = 0 := fun a => by simp only [cross]; ring
    rw [signedArea2_ofList, hJ, ringSum_join hc hc0, List.map_cons, List.sum_cons,
      ringSum_reverse hc, signedArea2_ofList, totalArea2]
    simp only [signedArea2_ofList]
    ring
  have := signedArea2_of_winding_rect (RawPolygon.ofList J) hx hy c
    (fun p h1 h2 h3 h4 => by rw [hw, hin p h1 h2 h3 h4]; ring)
    (fun p h => by rw [hw, hout p h]; ring)
  linarith

/-- The test: with the area off by less than a rectangle, no turn is too many. -/
theorem turns_eq_zero {c : ℤ} {A a a' : ℝ} (hA : 0 < A) (h : a' = a + 2 * (c * A))
    (hlt : |a' - a| < 2 * A) : c = 0 := by
  have h1 : |(c : ℝ)| < 1 := by
    have e : a' - a = c * (2 * A) := by linarith
    rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * A)] at hlt
    exact lt_of_mul_lt_mul_right (by linarith) (by linarith : (0 : ℝ) ≤ 2 * A)
  have h2 : |c| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.1 h2

end ComputationalGeometry
