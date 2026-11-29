import LeanComputationalGeometry.Extremal.ConvexPolygon

/-!
# Triangulating a finite point set: `2n − h − 2` triangles

Graham-scan triangulation. Around the lexicographically first point `P`, the
other points `Q₀, …, Q_{n−2}` in angular order give the fan of `n − 2`
triangles. While the polygon `P, Q_{s₀}, Q_{s₁}, …` (positions `S`) has a
reflex vertex `Q_b`, add the pocket triangle `Q_{prev b} Q_{next b} Q_b` and
remove `b`. Each pocket is interior-disjoint from the fan region of the
current polygon, and the region only grows, so all triangles stay pairwise
interior-disjoint. When no reflex vertex remains, the polygon is strictly
convex and its vertices are exactly the points not in the convex hull of the
others (`h` of them); every removed point was inside a triangle of three
others. The count is `(n − 2) + (n − h) = 2n − h − 2`.
-/

namespace ComputationalGeometry

open Set Point2D MeasureTheory

/-- A point of `LexAfter P` on the ray from `P` through another such point
inherits strict orientations: the non-strict half of `orient_trans`. -/
theorem orient_trans_nonstrict {P u v w : Point2D} (hu : LexAfter P u) (hv : LexAfter P v)
    (hw : LexAfter P w) (h₁ : 0 ≤ orient P u v) (h₂ : 0 < orient P v w) : 0 < orient P u w := by
  rcases h₁.lt_or_eq with h₁ | h₁
  · exact orient_trans hu hv hw h₁ h₂
  simp only [orient_def] at *
  rcases hv with hv | ⟨hv, hvy⟩
  · -- `v` strictly to the right: `vx · (u × w) = ux · (v × w) + wx · (u × v)`
    have id : (v.x - P.x) * ((u.x - P.x) * (w.y - P.y) - (u.y - P.y) * (w.x - P.x)) =
        (u.x - P.x) * ((v.x - P.x) * (w.y - P.y) - (v.y - P.y) * (w.x - P.x)) +
          (w.x - P.x) * ((u.x - P.x) * (v.y - P.y) - (u.y - P.y) * (v.x - P.x)) := by ring
    have hux : 0 < u.x - P.x := by
      rcases hu with hu | ⟨hu, huy⟩
      · linarith
      · exfalso
        have h0 : u.x - P.x = 0 := by linarith
        rw [h0] at h₁
        have : (u.y - P.y) * (v.x - P.x) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> linarith
    rw [← h₁, mul_zero, add_zero] at id
    have : 0 < (v.x - P.x) * ((u.x - P.x) * (w.y - P.y) - (u.y - P.y) * (w.x - P.x)) := by
      rw [id]; exact mul_pos hux h₂
    exact pos_of_mul_pos_right this (by linarith)
  · -- `v` straight above `P`: then `w` would be to the left
    exfalso
    have hwx : 0 ≤ w.x - P.x := by rcases hw with hw | hw <;> [linarith; linarith [hw.1]]
    have : v.x - P.x = 0 := by linarith
    rw [this] at h₂
    nlinarith

/-! ## Successor and predecessor in a set of positions -/

/-- The next position of `S` after `a` (or `a` itself if there is none). -/
noncomputable def nxt (S : Finset ℕ) (a : ℕ) : ℕ :=
  if h : (S.filter (a < ·)).Nonempty then (S.filter (a < ·)).min' h else a

/-- The previous position of `S` before `a` (or `a` itself if there is none). -/
noncomputable def prv (S : Finset ℕ) (a : ℕ) : ℕ :=
  if h : (S.filter (· < a)).Nonempty then (S.filter (· < a)).max' h else a

theorem nxt_spec {S : Finset ℕ} {a c : ℕ} (hc : c ∈ S) (hac : a < c) :
    nxt S a ∈ S ∧ a < nxt S a ∧ nxt S a ≤ c ∧ ∀ d ∈ S, a < d → nxt S a ≤ d := by
  have hne : (S.filter (a < ·)).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩⟩
  have hmem := Finset.min'_mem _ hne
  simp only [Finset.mem_filter] at hmem
  simp only [nxt, hne, ↓reduceDIte]
  exact ⟨hmem.1, hmem.2, Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc, hac⟩),
    fun d hd had => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hd, had⟩)⟩

theorem prv_spec {S : Finset ℕ} {a c : ℕ} (hc : c ∈ S) (hca : c < a) :
    prv S a ∈ S ∧ prv S a < a ∧ c ≤ prv S a ∧ ∀ d ∈ S, d < a → d ≤ prv S a := by
  have hne : (S.filter (· < a)).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, hca⟩⟩
  have hmem := Finset.max'_mem _ hne
  simp only [Finset.mem_filter] at hmem
  simp only [prv, hne, ↓reduceDIte]
  exact ⟨hmem.1, hmem.2, Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hc, hca⟩),
    fun d hd hda => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hd, hda⟩)⟩

/-- Removing `b` changes the successor only of its predecessor. -/
theorem nxt_erase {S : Finset ℕ} {a b : ℕ} (hc : ∃ c ∈ S.erase b, a < c) :
    nxt (S.erase b) a = if nxt S a = b then nxt S b else nxt S a := by
  obtain ⟨c, hcS, hac⟩ := hc
  have hcS' := Finset.mem_of_mem_erase hcS
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec hcS' hac
  obtain ⟨e1, e2, e3, e4⟩ := nxt_spec hcS hac
  split_ifs with hb
  · -- `b` was the successor: the new successor is `b`'s successor
    have hbc : b < c := lt_of_le_of_ne (hb ▸ n3) (fun h => (Finset.ne_of_mem_erase hcS) h.symm)
    obtain ⟨m1, m2, m3, m4⟩ := nxt_spec hcS' hbc
    apply le_antisymm
    · exact e4 _ (Finset.mem_erase.mpr ⟨fun h => by omega, m1⟩) (by omega)
    · apply m4 _ (Finset.mem_of_mem_erase e1)
      rcases lt_or_eq_of_le (hb ▸ n4 _ (Finset.mem_of_mem_erase e1) e2) with h | h
      · exact h
      · exact absurd h.symm (Finset.ne_of_mem_erase e1)
  · apply le_antisymm
    · exact e4 _ (Finset.mem_erase.mpr ⟨hb, n1⟩) n2
    · exact n4 _ (Finset.mem_of_mem_erase e1) e2

/-! ## One step of the scan -/

section Scan

variable {n : ℕ} (x : Fin n → Point2D) (i₀ : Fin n) (q : ℕ → Fin n)

/-- `p` is in the fan of the polygon `P, Q_{s₀}, Q_{s₁}, …` with positions `S`. -/
def FanCover (S : Finset ℕ) (p : Point2D) : Prop :=
  ∃ a ∈ S, (∃ c ∈ S, a < c) ∧ p ∈ convexHull ℝ {x i₀, x (q a), x (q (nxt S a))}

variable {x i₀ q}

/-- A closed triangle is described by its edge signs when it turns left. -/
theorem mem_tri_of_ccw {a b c p : Point2D} (h : 0 < orient a b c) :
    p ∈ convexHull ℝ {a, b, c} ↔ 0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p :=
  Triangle.mem_toSet_iff_containsTest (T := ⟨a, b, c⟩) h p

/-- The reflex vertex `Q_b` lies in the triangle `P Q_u Q_w` of its neighbours. -/
theorem reflex_mem {u b w : ℕ}
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    (hub : u < b) (hbw : b < w) (hw : w < n - 1)
    (hrefl : orient (x (q u)) (x (q b)) (x (q w)) < 0) :
    x (q b) ∈ convexHull ℝ {x i₀, x (q u), x (q w)} := by
  rw [mem_tri_of_ccw (hord u w (hub.trans hbw) hw)]
  refine ⟨(hord u b hub (by omega)).le, ?_, ?_⟩
  · rw [orient_swap₂₃] at hrefl; linarith
  · have := hord b w hbw hw
    have e : orient (x (q w)) (x i₀) (x (q b)) = orient (x i₀) (x (q b)) (x (q w)) := by
      simp only [orient_def]; ring
    rw [e]; exact this.le

/-- **The pocket misses the fan.** The interior of the pocket triangle at a
reflex vertex `b` of `S` (neighbours `u = prv S b`, `w = nxt S b`) does not
meet the closed fan of `S`. -/
theorem pocket_disjoint {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)))
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0)
    {p : Point2D}
    (hp : p ∈ interior (convexHull ℝ {x (q (prv S b)), x (q (nxt S b)), x (q b)})) :
    ¬ FanCover x i₀ q S p := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, u4⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, w4⟩ := nxt_spec hcw hbcw
  set u := prv S b
  set w := nxt S b
  set P := x i₀
  set A := x (q u); set B := x (q b); set C := x (q w)
  have hwn := hS w w1
  have hD : 0 < orient A C B := by rw [orient_swap₂₃]; linarith
  obtain ⟨k1, k2, k3⟩ := (Triangle.mem_interior_toSet_iff (T := ⟨A, C, B⟩) hD p).mp hp
  have hPAB := hord u b u2 (by omega)
  have hPAC := hord u w (by omega) hwn
  have hPBC := hord b w w2 hwn
  have i1 : orient A C B * orient P A p =
      orient A C p * orient P A B + orient B A p * orient P A C := by simp only [orient_def]; ring
  have i2 : orient A C B * orient P p C =
      orient C B p * orient P A C + orient A C p * orient P B C := by simp only [orient_def]; ring
  have hA : 0 < orient P A p := pos_of_mul_pos_right (by rw [i1]; positivity) hD.le
  have hC : 0 < orient P p C := pos_of_mul_pos_right (by rw [i2]; positivity) hD.le
  have hpH : LexAfter P p := lexAfter_of_between (hlex u (by omega)) (hlex w hwn) hPAC hA hC
  rintro ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec hc hac
  have han := hS a ha
  have hnn := hS _ n1
  obtain ⟨f1, f2, f3⟩ := (mem_tri_of_ccw (hord a _ n2 hnn)).mp hpa
  have f3' : 0 ≤ orient P p (x (q (nxt S a))) := by rw [orient_rotate]; exact f3
  rcases lt_trichotomy a u with hau | rfl | hau
  · -- before the pocket: the fan triangle ends at or before `u`
    have hle : nxt S a ≤ u := n4 u u1 hau
    rcases hle.lt_or_eq with hlt | heq
    · have := orient_trans_nonstrict hpH (hlex _ hnn) (hlex u (by omega)) f3' (hord _ u hlt (by omega))
      rw [orient_swap₂₃] at this; linarith
    · rw [heq] at f3'; rw [orient_swap₂₃] at f3'; linarith
  · -- the fan triangle at `u` ends at `b`, across the edge `u b`
    have : nxt S u = b := le_antisymm (n4 b hb u2) (by
      by_contra hlt; push Not at hlt
      have := u4 _ n1 hlt; omega)
    rw [this] at f2
    rw [orient_swap₁₂] at k3; linarith
  · rcases lt_trichotomy a b with hab | rfl | hab
    · have := u4 a ha hab; omega
    · -- the fan triangle at `b` ends at `w`, across the edge `b w`
      rw [orient_swap₁₂] at k2; linarith
    · have hwa : w ≤ a := w4 a ha hab
      rcases hwa.lt_or_eq with hlt | heq
      · have := orient_trans hpH (hlex w hwn) (hlex a han) hC (hord w a hlt han)
        rw [orient_swap₂₃] at this; linarith
      · rw [← heq] at f1; rw [orient_swap₂₃] at hC; linarith

/-- The successor of `prv S b` is `b`. -/
theorem nxt_prv {S : Finset ℕ} {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) : nxt S (prv S b) = b := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨u1, u2, -, u4⟩ := prv_spec hcu hcub
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec hb u2
  refine le_antisymm n3 ?_
  by_contra hlt; push Not at hlt
  have := u4 _ n1 hlt; omega

/-- If the successor of `a` is `b`, then `a` is the predecessor of `b`. -/
theorem prv_of_nxt {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hab : a < b) (hn : nxt S a = b) :
    prv S b = a := by
  obtain ⟨u1, -, u3, -⟩ := prv_spec ha hab
  refine le_antisymm ?_ u3
  by_contra hlt; push Not at hlt
  have := (nxt_spec u1 hlt).2.2.1
  have := (prv_spec ha hab).2.1
  omega

/-- **The fan region does not shrink.** Removing a reflex vertex `b`, every
point of the old fan is in the new one. -/
theorem cover_erase {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0) {p : Point2D}
    (hp : FanCover x i₀ q S p) : FanCover x i₀ q (S.erase b) p := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hwn := hS _ w1
  have hQb := reflex_mem hord u2 w2 hwn hrefl
  have hu' : prv S b ∈ S.erase b := Finset.mem_erase.mpr ⟨u2.ne, u1⟩
  have hw' : nxt S b ∈ S.erase b := Finset.mem_erase.mpr ⟨w2.ne', w1⟩
  have hnu : nxt (S.erase b) (prv S b) = nxt S b := by
    rw [nxt_erase ⟨_, hw', u2.trans w2⟩]
    simp only [nxt_prv hb ⟨cu, hcu, hcub⟩, ↓reduceIte]
  have big : convexHull ℝ {x i₀, x (q (prv S b)), x (q (nxt S (prv S b)))} ⊆
        convexHull ℝ {x i₀, x (q (prv S b)), x (q (nxt S b))} ∧
      convexHull ℝ {x i₀, x (q b), x (q (nxt S b))} ⊆
        convexHull ℝ {x i₀, x (q (prv S b)), x (q (nxt S b))} := by
    rw [nxt_prv hb ⟨cu, hcu, hcub⟩]
    constructor <;> refine convexHull_min ?_ (convex_convexHull ℝ _) <;> intro y hy <;>
      simp only [mem_insert_iff, mem_singleton_iff] at hy <;>
      rcases hy with rfl | rfl | rfl <;>
      first | exact hQb | exact subset_convexHull ℝ _ (by simp)
  obtain ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩ := hp
  by_cases hab : a = b
  · subst hab
    exact ⟨prv S a, hu', ⟨_, hw', u2.trans w2⟩, by rw [hnu]; exact big.2 hpa⟩
  by_cases hau : a = prv S b
  · subst hau
    exact ⟨prv S b, hu', ⟨_, hw', u2.trans w2⟩, by rw [hnu]; exact big.1 hpa⟩
  -- elsewhere the triangle is unchanged
  have hn1 := nxt_spec hc hac
  have hnb : nxt S a ≠ b := fun h => hau (prv_of_nxt ha (h ▸ hn1.2.1) h).symm
  refine ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, ⟨nxt S a, Finset.mem_erase.mpr ⟨hnb, hn1.1⟩, hn1.2.1⟩, ?_⟩
  rw [nxt_erase ⟨nxt S a, Finset.mem_erase.mpr ⟨hnb, hn1.1⟩, hn1.2.1⟩]
  simp only [hnb, ↓reduceIte]
  exact hpa

/-- The pocket lies in the new fan (the triangle at `u`, now ending at `w`). -/
theorem pocket_cover {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0) {p : Point2D}
    (hp : p ∈ convexHull ℝ {x (q (prv S b)), x (q (nxt S b)), x (q b)}) :
    FanCover x i₀ q (S.erase b) p := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hQb := reflex_mem hord u2 w2 (hS _ w1) hrefl
  have hw' : nxt S b ∈ S.erase b := Finset.mem_erase.mpr ⟨w2.ne', w1⟩
  refine ⟨prv S b, Finset.mem_erase.mpr ⟨u2.ne, u1⟩, ⟨_, hw', u2.trans w2⟩, ?_⟩
  rw [nxt_erase ⟨_, hw', u2.trans w2⟩]
  simp only [nxt_prv hb ⟨cu, hcu, hcub⟩, ↓reduceIte]
  refine convexHull_min ?_ (convex_convexHull ℝ _) hp
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact hQb

end Scan

/-- A counterclockwise triangle has an interior point (its centroid). -/
theorem exists_mem_interior_of_ccw {a b c : Point2D} (h : 0 < orient a b c) :
    ∃ p, p ∈ interior (convexHull ℝ {a, b, c}) := by
  refine ⟨(1 / 3 : ℝ) • (a + b + c), (Triangle.mem_interior_toSet_iff (T := ⟨a, b, c⟩) h _).mpr ?_⟩
  have e1 : orient a b ((1 / 3 : ℝ) • (a + b + c)) = orient a b c / 3 := by
    simp only [orient_def, x_smul, y_smul, x_add, y_add]; ring
  have e2 : orient b c ((1 / 3 : ℝ) • (a + b + c)) = orient a b c / 3 := by
    simp only [orient_def, x_smul, y_smul, x_add, y_add]; ring
  have e3 : orient c a ((1 / 3 : ℝ) • (a + b + c)) = orient a b c / 3 := by
    simp only [orient_def, x_smul, y_smul, x_add, y_add]; ring
  exact ⟨by rw [e1]; positivity, by rw [e2]; positivity, by rw [e3]; positivity⟩

section Scan

variable {n : ℕ} {x : Fin n → Point2D} {i₀ : Fin n} {q : ℕ → Fin n}

variable (x i₀ q) in
/-- The invariant of the scan: triangles on three distinct points, pairwise
interior-disjoint, inside the fan of the current polygon `S`, and all points
in the hull of `P` and the polygon's vertices. -/
def ScanInv (S : Finset ℕ) (G : Finset (Fin n × Fin n × Fin n)) : Prop :=
  (∀ t ∈ G, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
    (G : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint (fun t => interior (triOf x t).toSet) ∧
    (∀ t ∈ G, ∀ p ∈ (triOf x t).toSet, FanCover x i₀ q S p) ∧
    (∀ i, x i ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ))))

variable (x i₀ q) in
/-- `Q_b` lies in a triangle of `P` and two other points. -/
def NonVertexAt (b : ℕ) : Prop :=
  ∃ u w, u ≠ b ∧ w ≠ b ∧ u < n - 1 ∧ w < n - 1 ∧ x (q b) ∈ convexHull ℝ {x i₀, x (q u), x (q w)}

variable (x q) in
/-- The polygon `S` turns left at every vertex with two neighbours. -/
def NoReflex (S : Finset ℕ) : Prop :=
  ∀ b ∈ S, (∃ c ∈ S, c < b) → (∃ c ∈ S, b < c) → 0 < orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b)))

theorem q_ne (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {a c : ℕ} (hac : a ≠ c) (ha : a < n - 1) (hc : c < n - 1) : q a ≠ q c := by
  intro h
  rcases lt_or_gt_of_ne hac with h1 | h1
  · have := hord a c h1 hc; rw [h] at this; simp at this
  · have := hord c a h1 ha; rw [h] at this; simp at this

/-- **The scan.** From any state satisfying the invariant, removing reflex
vertices one at a time (adding their pockets) reaches a polygon with no reflex
vertex; each removal adds one triangle, and every removed point lies in a
triangle of `P` and two other points. -/
theorem scan (hx : NoThreeCollinear x)
    (hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)))
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b))) :
    ∀ k (S : Finset ℕ) (G : Finset (Fin n × Fin n × Fin n)), S.card = k →
      (∀ a ∈ S, a < n - 1) → ScanInv x i₀ q S G →
      ∃ S' G', S' ⊆ S ∧ ScanInv x i₀ q S' G' ∧ G'.card + S'.card = G.card + S.card ∧
        (∀ b ∈ S, b ∉ S' → NonVertexAt x i₀ q b) ∧ NoReflex x q S' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S G hk hS hinv
  by_cases hr : NoReflex x q S
  · exact ⟨S, G, subset_rfl, hinv, rfl, fun b hb hb' => absurd hb hb', hr⟩
  simp only [NoReflex, not_forall, not_lt] at hr
  obtain ⟨b, hb, hu, hw, hle⟩ := hr
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hbn := hS b hb
  have hwn := hS _ w1
  have hun := hS _ u1
  have hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0 :=
    lt_of_le_of_ne hle (hx _ _ _ (q_ne hord u2.ne hun hbn) (q_ne hord (u2.trans w2).ne hun hwn)
      (q_ne hord w2.ne hbn hwn))
  set t : Fin n × Fin n × Fin n := (q (prv S b), q (nxt S b), q b)
  have hccw : 0 < orient (x t.1) (x t.2.1) (x t.2.2) := by
    show 0 < orient (x (q (prv S b))) (x (q (nxt S b))) (x (q b))
    rw [orient_swap₂₃]; linarith
  obtain ⟨hdist, hdisj, hcov, hhull⟩ := hinv
  have hmiss : ∀ p ∈ interior (triOf x t).toSet, ¬ FanCover x i₀ q S p := fun p hp =>
    pocket_disjoint hS hlex hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl hp
  have htG : t ∉ G := by
    intro htG
    obtain ⟨p, hp⟩ := exists_mem_interior_of_ccw hccw
    exact hmiss p hp (hcov t htG p (interior_subset hp))
  have hinv' : ScanInv x i₀ q (S.erase b) (insert t G) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t' ht'
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · exact ⟨q_ne hord (u2.trans w2).ne hun hwn, q_ne hord u2.ne hun hbn,
          q_ne hord w2.ne' hwn hbn⟩
      · exact hdist t' ht'
    · rw [Finset.coe_insert]
      refine hdisj.insert fun t' ht' _ => ?_
      rw [Set.disjoint_left]
      intro p hp hp'
      exact hmiss p hp (hcov t' ht' p (interior_subset hp'))
    · intro t' ht' p hp
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · exact pocket_cover hS hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl hp
      · exact cover_erase hS hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl (hcov t' ht' p hp)
    · intro i
      refine convexHull_min ?_ (convex_convexHull ℝ _) (hhull i)
      intro y hy
      rcases (Set.mem_insert_iff.mp hy) with rfl | ⟨a, ha, rfl⟩
      · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      by_cases hab : a = b
      · subst hab
        refine convexHull_mono ?_ (reflex_mem hord u2 w2 hwn hrefl)
        intro z hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨prv S a, by simp [u2.ne, u1], rfl⟩
        · exact Set.mem_insert_of_mem _ ⟨nxt S a, by simp [w2.ne', w1], rfl⟩
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨a, by simp [hab, ha], rfl⟩)
  have hcard : (S.erase b).card < k := by
    have := Finset.card_pos.mpr ⟨b, hb⟩
    rw [Finset.card_erase_of_mem hb, ← hk]; omega
  obtain ⟨S', G', hsub, hinv'', hc, hnv, hnr⟩ := ih _ hcard (S.erase b) (insert t G) rfl
    (fun a ha => hS a (Finset.mem_of_mem_erase ha)) hinv'
  refine ⟨S', G', hsub.trans (Finset.erase_subset _ _), hinv'', ?_, ?_, hnr⟩
  · rw [hc, Finset.card_insert_of_notMem htG, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  · intro b' hb' hb''
    by_cases hbb : b' = b
    · subst hbb
      exact ⟨prv S b', nxt S b', u2.ne, w2.ne', hun, hwn, reflex_mem hord u2 w2 hwn hrefl⟩
    · exact hnv b' (Finset.mem_erase.mpr ⟨hbb, hb'⟩) hb''

end Scan

end ComputationalGeometry
