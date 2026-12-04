import LeanComputationalGeometry.Extremal.ConvexPolygon
import LeanComputationalGeometry.Clip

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

open Classical in
/-- The number of points not in the convex hull of the others: the vertices of
the convex hull. -/
noncomputable def hullCount {n : ℕ} (x : Fin n → Point2D) : ℕ :=
  (Finset.univ.filter fun i => x i ∉ convexHull ℝ (x '' {j | j ≠ i})).card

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

/-- **Splitting a triangle at an inner point.** If `B` is strictly inside the
counterclockwise triangle `P A C`, the triangle is the union of `P A B`,
`P B C` and `A C B`. -/
theorem tri_split {P A B C p : Point2D} (hPAB : 0 < orient P A B) (hPBC : 0 < orient P B C)
    (hACB : 0 < orient A C B) (hPAC : 0 < orient P A C) (hp : p ∈ convexHull ℝ {P, A, C}) :
    p ∈ convexHull ℝ {P, A, B} ∨ p ∈ convexHull ℝ {P, B, C} ∨ p ∈ convexHull ℝ {A, C, B} := by
  obtain ⟨h1, h2, h3⟩ := (mem_tri_of_ccw hPAC).mp hp
  rw [mem_tri_of_ccw hPAB, mem_tri_of_ccw hPBC, mem_tri_of_ccw hACB]
  -- the three orientations at `B` are tied by positive weights
  have id : orient A C B * orient B P p + orient P B C * orient B A p +
      orient P A B * orient B C p = 0 := by simp only [orient_def]; ring
  have e1 : orient A B p = -orient B A p := by simp only [orient_def]; ring
  have e2 : orient P B p = -orient B P p := by simp only [orient_def]; ring
  have e3 : orient C B p = -orient B C p := by simp only [orient_def]; ring
  rw [e1, e2, e3]
  by_cases c1 : 0 ≤ orient B P p ∧ orient B A p ≤ 0
  · exact Or.inl ⟨h1, by linarith [c1.2], c1.1⟩
  by_cases c2 : orient B P p ≤ 0 ∧ 0 ≤ orient B C p
  · exact Or.inr (Or.inl ⟨by linarith [c2.1], c2.2, h3⟩)
  by_cases c3 : 0 ≤ orient B A p ∧ orient B C p ≤ 0
  · exact Or.inr (Or.inr ⟨h2, by linarith [c3.2], c3.1⟩)
  exfalso
  simp only [not_and, not_le] at c1 c2 c3
  rcases lt_trichotomy (orient B P p) 0 with hu | hu | hu
  · have hw := c2 hu.le
    have hv : orient B A p < 0 := by
      by_contra h; push Not at h; linarith [c3 h]
    nlinarith [mul_pos hACB (neg_pos.mpr hu), mul_pos hPBC (neg_pos.mpr hv),
      mul_pos hPAB (neg_pos.mpr hw)]
  · have hv := c1 hu.ge
    have hw := c2 hu.le
    linarith [c3 hv.le]
  · have hv := c1 hu.le
    have hw : 0 < orient B C p := by
      by_contra h; push Not at h; linarith [c3 hv.le, h]
    nlinarith [mul_pos hACB hu, mul_pos hPBC hv, mul_pos hPAB hw]

/-- **The fan is exactly covered.** If the triangles `G` cover the fan of `S`,
then after removing the reflex vertex `b` the triangles `G` and the pocket
cover the new fan: the new triangle at `prv S b` splits at `Q_b` into the two
old fan triangles and the pocket. -/
theorem cover_step {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {b : ℕ} (hb : b ∈ S) (hu : ∃ c ∈ S, c < b) (hw : ∃ c ∈ S, b < c)
    (hrefl : orient (x (q (prv S b))) (x (q b)) (x (q (nxt S b))) < 0)
    {G : Finset (Fin n × Fin n × Fin n)}
    (hcov : ∀ p, FanCover x i₀ q S p → ∃ t ∈ G, p ∈ (triOf x t).toSet) :
    ∀ p, FanCover x i₀ q (S.erase b) p →
      ∃ t ∈ insert (q (prv S b), q (nxt S b), q b) G, p ∈ (triOf x t).toSet := by
  obtain ⟨cu, hcu, hcub⟩ := hu
  obtain ⟨cw, hcw, hbcw⟩ := hw
  obtain ⟨u1, u2, -, -⟩ := prv_spec hcu hcub
  obtain ⟨w1, w2, -, -⟩ := nxt_spec hcw hbcw
  have hwn := hS _ w1
  have hbn := hS _ hb
  have hw' : nxt S b ∈ S.erase b := Finset.mem_erase.mpr ⟨w2.ne', w1⟩
  have hnub : nxt S (prv S b) = b := nxt_prv hb ⟨cu, hcu, hcub⟩
  have hnu : nxt (S.erase b) (prv S b) = nxt S b := by
    rw [nxt_erase ⟨_, hw', u2.trans w2⟩]
    simp only [hnub, ↓reduceIte]
  have hACB : 0 < orient (x (q (prv S b))) (x (q (nxt S b))) (x (q b)) := by
    rw [orient_swap₂₃]; linarith
  rintro p ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
  have haS := Finset.mem_of_mem_erase ha
  by_cases hau : a = prv S b
  · rw [hau, hnu] at hpa
    rcases tri_split (hord _ _ u2 hbn) (hord _ _ w2 hwn) hACB (hord _ _ (u2.trans w2) hwn) hpa
      with h | h | h
    · obtain ⟨t, ht, hpt⟩ := hcov p ⟨prv S b, u1, ⟨b, hb, u2⟩, by rw [hnub]; exact h⟩
      exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩
    · obtain ⟨t, ht, hpt⟩ := hcov p ⟨b, hb, ⟨_, w1, w2⟩, h⟩
      exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩
    · exact ⟨_, Finset.mem_insert_self _ _, h⟩
  · have hcS : c ∈ S := Finset.mem_of_mem_erase hc
    have hn1 := nxt_spec hcS hac
    have hnb : nxt S a ≠ b := fun h => hau (prv_of_nxt haS (h ▸ hn1.2.1) h).symm
    rw [nxt_erase ⟨c, hc, hac⟩] at hpa
    simp only [hnb, ↓reduceIte] at hpa
    obtain ⟨t, ht, hpt⟩ := hcov p ⟨a, haS, ⟨c, hcS, hac⟩, hpa⟩
    exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩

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
/-- The invariant of the scan: counterclockwise triangles, pairwise
interior-disjoint, inside the fan of the current polygon `S`, and all points
in the hull of `P` and the polygon's vertices. -/
def ScanInv (S : Finset ℕ) (G : Finset (Fin n × Fin n × Fin n)) : Prop :=
  (∀ t ∈ G, 0 < orient (x t.1) (x t.2.1) (x t.2.2)) ∧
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
      (∀ p, FanCover x i₀ q S p → ∃ t ∈ G, p ∈ (triOf x t).toSet) →
      ∃ S' G', S' ⊆ S ∧ G ⊆ G' ∧ ScanInv x i₀ q S' G' ∧ G'.card + S'.card = G.card + S.card ∧
        (∀ b ∈ S, b ∉ S' → NonVertexAt x i₀ q b ∧ (∃ c ∈ S, c < b) ∧ ∃ c ∈ S, b < c) ∧
        NoReflex x q S' ∧ (∀ p, FanCover x i₀ q S' p → ∃ t ∈ G', p ∈ (triOf x t).toSet) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S G hk hS hinv hcovG
  by_cases hr : NoReflex x q S
  · exact ⟨S, G, subset_rfl, subset_rfl, hinv, rfl, fun b hb hb' => absurd hb hb', hr, hcovG⟩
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
      · exact hccw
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
  obtain ⟨S', G', hsub, hGG, hinv'', hc, hnv, hnr, hcov'⟩ := ih _ hcard (S.erase b) (insert t G) rfl
    (fun a ha => hS a (Finset.mem_of_mem_erase ha)) hinv'
    (cover_step hS hord hb ⟨cu, hcu, hcub⟩ ⟨cw, hcw, hbcw⟩ hrefl hcovG)
  refine ⟨S', G', hsub.trans (Finset.erase_subset _ _),
    (Finset.subset_insert _ _).trans hGG, hinv'', ?_, ?_, hnr, hcov'⟩
  · rw [hc, Finset.card_insert_of_notMem htG, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  · intro b' hb' hb''
    by_cases hbb : b' = b
    · subst hbb
      exact ⟨⟨prv S b', nxt S b', u2.ne, w2.ne', hun, hwn, reflex_mem hord u2 w2 hwn hrefl⟩,
        ⟨cu, hcu, hcub⟩, ⟨cw, hcw, hbcw⟩⟩
    · obtain ⟨h1, ⟨c1, hc1, hc1'⟩, ⟨c2, hc2, hc2'⟩⟩ := hnv b' (Finset.mem_erase.mpr ⟨hbb, hb'⟩) hb''
      exact ⟨h1, ⟨c1, Finset.mem_of_mem_erase hc1, hc1'⟩, ⟨c2, Finset.mem_of_mem_erase hc2, hc2'⟩⟩

theorem nxt_range {m a : ℕ} (ha : a + 1 < m) : nxt (Finset.range m) a = a + 1 := by
  obtain ⟨-, h2, h3, -⟩ := nxt_spec (Finset.mem_range.mpr ha) (Nat.lt_succ_self a)
  omega

/-- **The fan satisfies the invariant.** -/
theorem scanInv_fan (hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)))
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    (hq0 : ∀ a, a < n - 1 → q a ≠ i₀) (hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i) :
    ScanInv x i₀ q (Finset.range (n - 1))
      ((Finset.range (n - 2)).image fun a => (i₀, q a, q (a + 1))) := by
  have mem : ∀ a, a + 1 < n - 1 → ∀ {p}, p ∈ interior (triOf x (i₀, q a, q (a + 1))).toSet →
      0 < orient (x i₀) (x (q a)) p ∧ 0 < orient (x i₀) p (x (q (a + 1))) := by
    intro a ha p hp
    obtain ⟨h1, -, h3⟩ := (Triangle.mem_interior_toSet_iff
      (show (triOf x (i₀, q a, q (a + 1))).IsCCW from hord a (a + 1) (by omega) ha) p).mp hp
    have h3' : 0 < orient (x (q (a + 1))) (x i₀) p := h3
    exact ⟨h1, by rw [orient_rotate]; exact h3'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at ha
    exact hord a (a + 1) (by omega) (by omega)
  · intro t ht t' ht' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ht'
    rw [Finset.mem_range] at ha ha'
    have haa : a ≠ a' := fun h => hne (by rw [h])
    rw [Function.onFun, Set.disjoint_left]
    have key : ∀ a a', a < a' → a' < n - 2 → ∀ p,
        p ∈ interior (triOf x (i₀, q a, q (a + 1))).toSet →
        p ∉ interior (triOf x (i₀, q a', q (a' + 1))).toSet := by
      intro a a' hlt ha' p hp hp'
      obtain ⟨-, k2⟩ := mem a (by omega) hp
      obtain ⟨m1, m2⟩ := mem a' (by omega) hp'
      have hpH := lexAfter_of_between (hlex a' (by omega)) (hlex (a' + 1) (by omega))
        (hord a' (a' + 1) (by omega) (by omega)) m1 m2
      rcases Nat.lt_or_ge (a + 1) a' with h | h
      · have := orient_trans hpH (hlex (a + 1) (by omega)) (hlex a' (by omega)) k2
          (hord (a + 1) a' h (by omega))
        rw [orient_swap₂₃] at this; linarith
      · have : a' = a + 1 := by omega
        rw [this] at m1; rw [orient_swap₂₃] at k2; linarith
    intro p hp hp'
    rcases lt_or_gt_of_ne haa with h | h
    · exact key a a' h ha' p hp hp'
    · exact key a' a h ha p hp' hp
  · intro t ht p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at ha
    refine ⟨a, Finset.mem_range.mpr (by omega), ⟨a + 1, Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
    rw [nxt_range (by omega)]
    exact hp
  · intro i
    by_cases hi : i = i₀
    · subst hi; exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · obtain ⟨a, ha, rfl⟩ := hsurj i hi
      exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨a, by simp [ha], rfl⟩)

/-- **A vertex of a strictly convex polygon is a vertex of the hull.** If `B` is
inside the polygon's convex hull and does not contain the vertex `V j`, then
`V j` is not in the convex hull of `B`. (The line through the two neighbours of
`V j` has `V j` strictly on one side and every other vertex on the other side
or on it; the half-plane beyond, with `V j` added, is convex.) -/
theorem StrictlyConvexSeq.not_mem_convexHull {k : ℕ} {V : Fin k → Point2D} (hk : 3 ≤ k)
    (hV : StrictlyConvexSeq V) (j : Fin k) {B : Set Point2D}
    (hB : B ⊆ convexHull ℝ (Set.range V)) (hvB : V j ∉ B) : V j ∉ convexHull ℝ B := by
  set W := rotSeq V j
  have hpos : 0 < k := by omega
  have hjl := j.isLt
  have hW0 : W 0 = V j := by simp [W, rotSeq, Nat.mod_eq_of_lt hjl]
  set f : Point2D → ℝ := fun p => orient (W (k - 1)) (W 1) p
  have hf0 : f (W 0) < 0 := by
    have := rotSeq_convex hV j (show 0 < 1 by omega) (show 1 < k - 1 by omega) (by omega)
    have e : f (W 0) = -orient (W 0) (W 1) (W (k - 1)) := by
      simp only [f, orient_def]; ring
    rw [e]; linarith
  have hfm : ∀ m, 0 < m → m < k → 0 ≤ f (W m) := by
    intro m hm hmk
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · rcases Nat.lt_or_ge m (k - 1) with h2 | h2
      · have := rotSeq_convex hV j h1 h2 (by omega)
        have e : f (W m) = orient (W 1) (W m) (W (k - 1)) := by simp only [f, orient_def]; ring
        rw [e]; exact this.le
      · have : m = k - 1 := by omega
        subst this; simp [f, orient_def]
    · have : m = 1 := by omega
      subst this; simp only [f, orient_def]; nlinarith
  -- every vertex is some `W m`
  have hsurj : ∀ i : Fin k, ∃ m, m < k ∧ W m = V i := by
    intro i
    refine ⟨(i + k - j) % k, Nat.mod_lt _ hpos, ?_⟩
    simp only [W, rotSeq]; congr 1; ext
    simp only
    rw [Nat.mod_add_mod, show i + k - j + j = i + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  set C : Set Point2D := {p | f (W 0) < f p} ∪ {W 0}
  have hC : Convex ℝ C := by
    intro p hp p' hp' a b ha hb hab
    have hcomb : f (a • p + b • p') = a * f p + b * f p' := orient_comb _ _ p p' hab
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · left; show f (W 0) < f (a • p + b • p'); rw [hcomb]
      simp only [Set.mem_ofPred_eq] at hp hp'
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hp ha']
      · subst ha'; simp at hab; subst hab; simpa using hp'
    · rw [Set.mem_singleton_iff] at hp'; subst hp'
      rcases hb.lt_or_eq with hb' | hb'
      · rcases ha.lt_or_eq with ha' | ha'
        · left; show f (W 0) < f (a • p + b • W 0); rw [hcomb]
          simp only [Set.mem_ofPred_eq] at hp
          nlinarith [mul_lt_mul_of_pos_left hp ha']
        · right; subst ha'; simp at hab; subst hab; simp
      · left; subst hb'; simp at hab; subst hab; simpa using hp
    · rw [Set.mem_singleton_iff] at hp; subst hp
      rcases ha.lt_or_eq with ha' | ha'
      · rcases hb.lt_or_eq with hb' | hb'
        · left; show f (W 0) < f (a • W 0 + b • p'); rw [hcomb]
          simp only [Set.mem_ofPred_eq] at hp'
          nlinarith [mul_lt_mul_of_pos_left hp' hb']
        · right; subst hb'; simp at hab; subst hab; simp
      · left; subst ha'; simp at hab; subst hab; simpa using hp'
    · rw [Set.mem_singleton_iff] at hp hp'; subst hp hp'
      right; rw [Set.mem_singleton_iff, ← add_smul, hab, one_smul]
  have hrange : Set.range V ⊆ C := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm, hWm⟩ := hsurj i
    rw [← hWm]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact Or.inr rfl
    · exact Or.inl (lt_of_lt_of_le hf0 (hfm m hm0 hm))
  have hBC : B ⊆ {p | f (W 0) < f p} := by
    intro p hp
    rcases convexHull_min hrange hC (hB hp) with h | h
    · exact h
    · exact absurd (hW0 ▸ (Set.mem_singleton_iff.mp h) ▸ hp) hvB
  have hhalf : Convex ℝ {p | f (W 0) < f p} := by
    intro p hp p' hp' a b ha hb hab
    show f (W 0) < f (a • p + b • p')
    rw [show f (a • p + b • p') = a * f p + b * f p' from orient_comb _ _ p p' hab]
    simp only [Set.mem_ofPred_eq] at hp hp'
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_lt_mul_of_pos_left hp ha']
    · subst ha'; simp at hab; subst hab; simpa using hp'
  intro hv
  have := convexHull_min hBC hhalf hv
  rw [← hW0] at this
  have h' : f (W 0) < f (W 0) := this
  exact lt_irrefl _ h'

/-- Consecutive elements of a finite set of positions, in increasing order, are
successor and predecessor of each other. -/
theorem nxt_orderEmb {S : Finset ℕ} {c : ℕ} (h : S.card = c) {t : ℕ} (ht : t + 1 < c) :
    nxt S (S.orderEmbOfFin h ⟨t, by omega⟩) = S.orderEmbOfFin h ⟨t + 1, ht⟩ := by
  set e := S.orderEmbOfFin h
  have hlt : e ⟨t, by omega⟩ < e ⟨t + 1, ht⟩ := e.strictMono (by simp [Fin.lt_def])
  obtain ⟨n1, n2, n3, n4⟩ := nxt_spec (S.orderEmbOfFin_mem h ⟨t + 1, ht⟩) hlt
  refine le_antisymm n3 ?_
  have hmem : nxt S (e ⟨t, by omega⟩) ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact n1
  obtain ⟨r, hr⟩ := hmem
  rw [← hr] at n2 ⊢
  have : t < r.val := by
    by_contra hcon; push Not at hcon
    have := e.monotone (show r ≤ ⟨t, by omega⟩ from Fin.le_def.mpr hcon)
    omega
  exact e.monotone (Fin.le_def.mpr (by simp; omega))


/-- **The final polygon.** A polygon with no reflex vertex, read from `P`, is
strictly convex, and its vertices together with `P` are exactly the hull
vertices, given that every point is in its hull and every other position was
removed as a non-vertex. -/
theorem hullCount_eq (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    (hq0 : ∀ a, a < n - 1 → q a ≠ i₀) (hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i)
    {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1) (h2 : 2 ≤ S.card) (hnr : NoReflex x q S)
    (hhull : ∀ i, x i ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ))))
    (hrem : ∀ b, b < n - 1 → b ∉ S → NonVertexAt x i₀ q b) :
    hullCount x = S.card + 1 := by
  classical
  set c := S.card
  set e := S.orderEmbOfFin rfl
  have he : ∀ t : Fin c, e t ∈ S := fun t => S.orderEmbOfFin_mem rfl t
  -- the closed polygon `P, Q_{e 0}, …, Q_{e (c-1)}`
  let eN : ℕ → ℕ := fun t => if h : t < c then e ⟨t, h⟩ else 0
  let V : Fin (c + 1) → Point2D := fun j => if j.val = 0 then x i₀ else x (q (eN (j.val - 1)))
  have heN : ∀ t (h : t < c), eN t = e ⟨t, h⟩ := fun t h => by simp [eN, h]
  have hmono : ∀ a b, a < b → b < c → eN a < eN b := fun a b hab hb => by
    rw [heN a (by omega), heN b hb]; exact e.strictMono (by simp [Fin.lt_def, hab])
  have hlt : ∀ a, a < c → eN a < n - 1 := fun a ha => by rw [heN a ha]; exact hS _ (he _)
  have hang : ∀ a b, a < b → b < c → 0 < orient (x i₀) (x (q (eN a))) (x (q (eN b))) :=
    fun a b hab hb => hord _ _ (hmono a b hab hb) (hlt b hb)
  have hloc : ∀ a, a + 2 < c →
      0 < orient (x (q (eN a))) (x (q (eN (a + 1)))) (x (q (eN (a + 2)))) := by
    intro a ha
    have hn1 := nxt_orderEmb (S := S) rfl (t := a + 1) (by omega)
    have hn0 := nxt_orderEmb (S := S) rfl (t := a) (by omega)
    have hp := prv_of_nxt (he ⟨a, by omega⟩) (e.strictMono (by simp [Fin.lt_def])) hn0
    have := hnr (e ⟨a + 1, by omega⟩) (he _) ⟨e ⟨a, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
      ⟨e ⟨a + 2, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
    rw [hp, hn1] at this
    rwa [heN a (by omega), heN (a + 1) (by omega), heN (a + 2) (by omega)]
  have hconvQ := chain_convex (O := x i₀) (m := c) (fun t => x (q (eN t))) hang hloc
  have hV : StrictlyConvexSeq V := by
    intro i j k hij hjk
    have hij' := Fin.lt_def.mp hij
    have hjk' := Fin.lt_def.mp hjk
    have hk := k.isLt
    have hj0 : j.val ≠ 0 := by omega
    have hk0 : k.val ≠ 0 := by omega
    simp only [V, hj0, hk0, ↓reduceIte]
    split_ifs with hi0
    · exact hang _ _ (by omega) (by omega)
    · exact hconvQ _ _ _ (by omega) (by omega) (by omega)
  have hrange : insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ)) ⊆ Set.range V := by
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | ⟨a, ha, rfl⟩
    · exact ⟨0, by simp [V]⟩
    · have : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨t, rfl⟩ := this
      refine ⟨⟨t.val + 1, by omega⟩, ?_⟩
      simp [V, heN t.val t.isLt]
  have hinj : Function.Injective x := fun i j h => by
    by_contra hne; exact distinct_of_noThree hx hn hne h
  -- the hull vertices are `i₀` and the `q a`, `a ∈ S`
  have hset : (Finset.univ.filter fun i => x i ∉ convexHull ℝ (x '' {j | j ≠ i})) =
      insert i₀ (S.image q) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hv
      by_contra hcon
      push Not at hcon
      obtain ⟨b, hb, rfl⟩ := hsurj i hcon.1
      have hbS : b ∉ S := fun h => hcon.2 b h rfl
      obtain ⟨u, w, hu, hw, hun, hwn, hmem⟩ := hrem b hb hbS
      apply hv
      refine convexHull_mono ?_ hmem
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨i₀, (hq0 b hb).symm, rfl⟩
      · exact ⟨q u, q_ne hord hu hun hb, rfl⟩
      · exact ⟨q w, q_ne hord hw hwn hb, rfl⟩
    · intro hi
      have hB : x '' {j | j ≠ i} ⊆ convexHull ℝ (Set.range V) := by
        rintro _ ⟨j, -, rfl⟩
        exact convexHull_mono hrange (hhull j)
      have hvi : ∃ jv, V jv = x i := by
        rcases hi with rfl | ⟨a, ha, rfl⟩
        · exact ⟨0, by simp [V]⟩
        · obtain ⟨jv, hjv⟩ := hrange (Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩)
          exact ⟨jv, hjv⟩
      obtain ⟨jv, hjv⟩ := hvi
      have := hV.not_mem_convexHull (by omega) jv hB (by
        rw [hjv]; rintro ⟨j, hj, hji⟩; exact hj (hinj hji))
      rwa [hjv] at this
  unfold hullCount
  rw [hset, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_image, not_exists, not_and]
      exact fun a ha => hq0 a (hS a ha)),
    Finset.card_image_of_injOn (fun a ha b hb hab => by
      by_contra hne; exact q_ne hord hne (hS a ha) (hS b hb) hab)]

end Scan

section Scan

variable {n : ℕ} {x : Fin n → Point2D} {i₀ : Fin n} {q : ℕ → Fin n}

/-- **No reflex vertex means convex.** A polygon read in angular order around
`P` that turns left at each vertex turns left at every triple of its vertices
(`chain_convex` on the increasing enumeration of `S`). -/
theorem noReflex_convex (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1) (hnr : NoReflex x q S) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → 0 < orient (x (q a)) (x (q b)) (x (q c)) := by
  classical
  set m := S.card
  set e := S.orderEmbOfFin rfl
  have he : ∀ t : Fin m, e t ∈ S := fun t => S.orderEmbOfFin_mem rfl t
  let eN : ℕ → ℕ := fun t => if h : t < m then e ⟨t, h⟩ else 0
  have heN : ∀ t (h : t < m), eN t = e ⟨t, h⟩ := fun t h => by simp [eN, h]
  have hmono : ∀ a b, a < b → b < m → eN a < eN b := fun a b hab hb => by
    rw [heN a (by omega), heN b hb]; exact e.strictMono (by simp [Fin.lt_def, hab])
  have hlt : ∀ a, a < m → eN a < n - 1 := fun a ha => by rw [heN a ha]; exact hS _ (he _)
  have hang : ∀ a b, a < b → b < m → 0 < orient (x i₀) (x (q (eN a))) (x (q (eN b))) :=
    fun a b hab hb => hord _ _ (hmono a b hab hb) (hlt b hb)
  have hloc : ∀ a, a + 2 < m →
      0 < orient (x (q (eN a))) (x (q (eN (a + 1)))) (x (q (eN (a + 2)))) := by
    intro a ha
    have hn1 := nxt_orderEmb (S := S) rfl (t := a + 1) (by omega)
    have hn0 := nxt_orderEmb (S := S) rfl (t := a) (by omega)
    have hp := prv_of_nxt (he ⟨a, by omega⟩) (e.strictMono (by simp [Fin.lt_def])) hn0
    have := hnr (e ⟨a + 1, by omega⟩) (he _) ⟨e ⟨a, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
      ⟨e ⟨a + 2, by omega⟩, he _, e.strictMono (by simp [Fin.lt_def])⟩
    rw [hp, hn1] at this
    rwa [heN a (by omega), heN (a + 1) (by omega), heN (a + 2) (by omega)]
  have hconvQ := chain_convex (O := x i₀) (m := m) (fun t => x (q (eN t))) hang hloc
  have hr : ∀ d ∈ S, ∃ t : Fin m, e t = d := fun d hd => by
    have : d ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hd
    exact this
  intro a ha b hb c hc hab hbc
  obtain ⟨i, rfl⟩ := hr a ha
  obtain ⟨j, rfl⟩ := hr b hb
  obtain ⟨k, rfl⟩ := hr c hc
  have := hconvQ i j k (e.lt_iff_lt.mp hab) (e.lt_iff_lt.mp hbc) k.isLt
  rw [heN i i.isLt, heN j j.isLt, heN k k.isLt] at this
  exact this

/-- **The fan of a convex polygon is its convex hull.** For a polygon with no
reflex vertex and at least two vertices besides `P`, every point of the convex
hull of `P` and the vertices lies in a fan triangle. The hull is cut out by the
half-planes of the polygon's edges, and the fan triangle is found as the last
one whose first ray has the point on its left. -/
theorem fanCover_of_mem_hull
    (hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)))
    {S : Finset ℕ} (hS : ∀ a ∈ S, a < n - 1) (h2 : 2 ≤ S.card) (hnr : NoReflex x q S)
    {p : Point2D} (hp : p ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S : Set ℕ)))) :
    FanCover x i₀ q S p := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs₀ : S.min' hne ∈ S := S.min'_mem hne
  have hl : S.max' hne ∈ S := S.max'_mem hne
  have hs₀l : S.min' hne < S.max' hne := S.min'_lt_max'_of_card (by omega)
  set s₀ := S.min' hne
  set l := S.max' hne
  have hconv := noReflex_convex hord hS hnr
  have hsub : ∀ {A B : Point2D}, 0 ≤ orient A B (x i₀) → (∀ a ∈ S, 0 ≤ orient A B (x (q a))) →
      0 ≤ orient A B p := by
    intro A B hP hQ
    refine convexHull_min ?_ (convex_left A B) hp
    rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact hP
    · exact hQ a ha
  -- the first ray, the last ray and the edges bound the hull
  have k1 : 0 ≤ orient (x i₀) (x (q s₀)) p := by
    refine hsub (by simp) fun a ha => ?_
    rcases (S.min'_le a ha).lt_or_eq with h | h
    · exact (hord _ _ h (hS a ha)).le
    · have e : x (q a) = x (q s₀) := by rw [← h]
      rw [e]; simp
  have k2 : 0 ≤ orient (x (q l)) (x i₀) p := by
    refine hsub (by simp) fun a ha => ?_
    rcases (S.le_max' a ha).lt_or_eq with h | h
    · rw [← orient_rotate]; exact (hord _ _ h (hS _ hl)).le
    · have e : x (q a) = x (q l) := by rw [h]
      rw [e]; simp
  have k3 : ∀ a ∈ S, a < l → 0 ≤ orient (x (q a)) (x (q (nxt S a))) p := by
    intro a ha hal
    obtain ⟨n1, n2, -, n4⟩ := nxt_spec hl hal
    refine hsub ?_ fun d hd => ?_
    · rw [orient_rotate]; exact (hord _ _ n2 (hS _ n1)).le
    rcases lt_trichotomy d a with h | rfl | h
    · rw [orient_rotate]; exact (hconv d hd a ha _ n1 h n2).le
    · simp
    · rcases (n4 d hd h).lt_or_eq with h' | h'
      · exact (hconv a ha _ n1 d hd n2 h').le
      · rw [← h']; simp
  -- the last vertex whose ray has `p` on its left
  set A := S.filter (fun a => a < l ∧ 0 ≤ orient (x i₀) (x (q a)) p)
  have hA : A.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hs₀l, k1⟩⟩
  obtain ⟨haS, hal, hpa⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  obtain ⟨n1, n2, n3, -⟩ := nxt_spec hl hal
  refine ⟨A.max' hA, haS, ⟨l, hl, hal⟩,
    (mem_tri_of_ccw (hord _ _ n2 (hS _ n1))).mpr ⟨hpa, k3 _ haS hal, ?_⟩⟩
  rcases n3.lt_or_eq with hlt | heq
  · have hnot : nxt S (A.max' hA) ∉ A := fun h => absurd (A.le_max' _ h) (not_le.mpr n2)
    have : orient (x i₀) (x (q (nxt S (A.max' hA)))) p < 0 := by
      by_contra hc; push Not at hc; exact hnot (Finset.mem_filter.mpr ⟨n1, hlt, hc⟩)
    have e : orient (x (q (nxt S (A.max' hA)))) (x i₀) p =
        -orient (x i₀) (x (q (nxt S (A.max' hA)))) p := by simp only [orient_def]; ring
    rw [e]; linarith
  · rw [heq]; exact k2

end Scan

/-- A counterclockwise triangle has three distinct vertices. -/
theorem ne_of_ccw {n : ℕ} {x : Fin n → Point2D} {t : Fin n × Fin n × Fin n}
    (h : 0 < orient (x t.1) (x t.2.1) (x t.2.2)) : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h <;> simp at h

/-- **Triangulation of a point set in general position.** For `n ≥ 3` points
with no three on a line and `h = hullCount x` hull vertices, there is a set `G`
of `2n − h − 2` index triples such that
* every triangle is counterclockwise (in particular non-degenerate),
* every input point is a vertex of some triangle,
* the interiors are pairwise disjoint,
* the triangles cover exactly the convex hull, and
* their areas add up to the Lebesgue measure of the convex hull.

Along the way, the hull has at least three vertices. -/
theorem exists_triangulation_complete {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    3 ≤ hullCount x ∧ ∃ G : Finset (Fin n × Fin n × Fin n), G.card + hullCount x + 2 = 2 * n ∧
      (∀ t ∈ G, 0 < orient (x t.1) (x t.2.1) (x t.2.2)) ∧
      (∀ i, ∃ t ∈ G, i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧
      (G : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint (fun t => interior (triOf x t).toSet) ∧
      (⋃ t ∈ G, (triOf x t).toSet) = convexHull ℝ (Set.range x) ∧
      ∑ t ∈ G, volume (triOf x t).toSet = volume (convexHull ℝ (Set.range x)) := by
  classical
  obtain ⟨i₀, q, inH, hq0, hord⟩ := exists_angular_order x hn hx
  have hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)) := fun a ha => inH (hq0 ha)
  have hq0' : ∀ a, a < n - 1 → q a ≠ i₀ := fun a ha => hq0 ha
  have hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i := by
    have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (n - 1))
      (t := Finset.univ.erase i₀) (fun a _ => q a)
      (fun a ha => Finset.mem_erase.mpr ⟨hq0' a (Finset.mem_range.mp ha), Finset.mem_univ _⟩)
      (fun a b ha hb h => by
        by_contra hne
        exact q_ne hord hne (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)
      (by simp [Finset.card_erase_of_mem])
    intro i hi
    obtain ⟨a, ha, h⟩ := this i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    exact ⟨a, Finset.mem_range.mp ha, h.symm⟩
  set G₀ := (Finset.range (n - 2)).image fun a => (i₀, q a, q (a + 1))
  have hG₀ : G₀.card = n - 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at h
    by_contra hne
    exact q_ne hord hne (by omega) (by omega) h.2.1
  -- the fan triangles cover the fan
  have hcov₀ : ∀ p, FanCover x i₀ q (Finset.range (n - 1)) p → ∃ t ∈ G₀, p ∈ (triOf x t).toSet := by
    rintro p ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
    rw [Finset.mem_range] at ha hc
    rw [nxt_range (by omega)] at hpa
    exact ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩, hpa⟩
  obtain ⟨S', G', hsub, hGG, hinv, hcard, hrem, hnr, hcov⟩ :=
    scan hx hlex hord _ (Finset.range (n - 1)) G₀ rfl
      (fun a ha => Finset.mem_range.mp ha) (scanInv_fan hlex hord hq0' hsurj) hcov₀
  obtain ⟨hccw, hdisj, hfan, hhull⟩ := hinv
  have hS' : ∀ a ∈ S', a < n - 1 := fun a ha => Finset.mem_range.mp (hsub ha)
  -- the two ends are never removed
  have h0 : 0 ∈ S' := by
    by_contra h
    obtain ⟨-, ⟨c, -, hc⟩, -⟩ := hrem 0 (Finset.mem_range.mpr (by omega)) h
    omega
  have hlast : n - 2 ∈ S' := by
    by_contra h
    obtain ⟨-, -, ⟨c, hc, hc'⟩⟩ := hrem (n - 2) (Finset.mem_range.mpr (by omega)) h
    have := Finset.mem_range.mp hc
    omega
  have h2 : 2 ≤ S'.card := by
    have : ({0, n - 2} : Finset ℕ) ⊆ S' := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair (by omega)] at this
  have hh := hullCount_eq hn hx hord hq0' hsurj hS' h2 hnr hhull
    (fun b hb hbS => (hrem b (Finset.mem_range.mpr hb) hbS).1)
  have hin : ∀ t ∈ G', (triOf x t).toSet ⊆ convexHull ℝ (Set.range x) := fun t _ =>
    convexHull_min (by
      intro p hp
      simp only [triOf, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ ⟨_, rfl⟩)
      (convex_convexHull ℝ _)
  have hunion : (⋃ t ∈ G', (triOf x t).toSet) = convexHull ℝ (Set.range x) := by
    refine subset_antisymm (iUnion₂_subset hin) fun p hp => ?_
    have hp' : p ∈ convexHull ℝ (insert (x i₀) ((fun a => x (q a)) '' (S' : Set ℕ))) :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact hhull i) (convex_convexHull ℝ _) hp
    obtain ⟨t, ht, hpt⟩ := hcov p (fanCover_of_mem_hull hord hS' h2 hnr hp')
    exact mem_iUnion₂.mpr ⟨t, ht, hpt⟩
  refine ⟨by omega, G', ?_, hccw, ?_, hdisj, hunion, ?_⟩
  · rw [hh]
    rw [Finset.card_range, hG₀] at hcard
    omega
  · -- every point is a vertex of a fan triangle
    intro i
    by_cases hi : i = i₀
    · exact ⟨_, hGG (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩), Or.inl hi⟩
    obtain ⟨a, ha, rfl⟩ := hsurj i hi
    rcases Nat.lt_or_ge a (n - 2) with h | h
    · exact ⟨_, hGG (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr h, rfl⟩), Or.inr (Or.inl rfl)⟩
    · refine ⟨_, hGG (Finset.mem_image.mpr ⟨n - 3, Finset.mem_range.mpr (by omega), rfl⟩),
        Or.inr (Or.inr ?_)⟩
      show q a = q (n - 3 + 1)
      congr 1; omega
  · refine le_antisymm (sum_volume_le G' (triOf x) hin hdisj) ?_
    rw [← hunion]
    exact measure_biUnion_finset_le G' _

/-- **The convex hull of `n ≥ 3` points in general position has at least three
vertices.** -/
theorem three_le_hullCount {n : ℕ} {x : Fin n → Point2D} (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    3 ≤ hullCount x :=
  (exists_triangulation_complete x hn hx).1

/-- **A triangulation with `2n − h − 2` triangles** (the weaker form used for
area bounds): distinct vertices, disjoint interiors, inside the convex hull. -/
theorem exists_triangulation {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ∃ G : Finset (Fin n × Fin n × Fin n), G.card + hullCount x + 2 = 2 * n ∧
      (∀ t ∈ G, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧
      (G : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint (fun t => interior (triOf x t).toSet) ∧
      (∀ t ∈ G, (triOf x t).toSet ⊆ convexHull ℝ (Set.range x)) := by
  obtain ⟨-, G, hcard, hccw, -, hdisj, hunion, -⟩ := exists_triangulation_complete x hn hx
  exact ⟨G, hcard, fun t ht => ne_of_ccw (hccw t ht), hdisj, fun t ht => by
    rw [← hunion]; exact subset_iUnion₂ (s := fun t _ => (triOf x t).toSet) t ht⟩

/-- **A small triangle from the triangulation.** Among `n ≥ 3` points with no
three on a line and `h` hull vertices, some three span area at most the area
of their convex hull divided by `2n − h − 2`. -/
theorem exists_small_triangle_hull {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤
        (volume (convexHull ℝ (Set.range x))).toReal / (2 * n - hullCount x - 2 : ℕ) := by
  obtain ⟨G, hcard, hdist, hdisj, hsub⟩ := exists_triangulation x hn hx
  have hfin : volume (convexHull ℝ (Set.range x)) ≠ ⊤ :=
    ((Set.finite_range x).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  have hne : G.Nonempty := by
    rw [← Finset.card_pos]
    have : hullCount x ≤ n := by
      classical
      unfold hullCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  obtain ⟨t, ht, hk⟩ := exists_area_le G hne (fun t => triOf x t) hfin (fun t ht => hsub t ht)
    hdisj
  refine ⟨t.1, t.2.1, t.2.2, (hdist t ht).1, (hdist t ht).2.1, (hdist t ht).2.2, ?_⟩
  have : (G.card : ℝ) = (2 * n - hullCount x - 2 : ℕ) := by
    congr 1; omega
  rw [← this]
  simpa [triOf, Triangle.signedArea2] using hk

/-- **The hull vertices form a convex chain.** For `n ≥ 3` points with no three
on a line, the `h = hullCount x` hull vertices, suitably enumerated, are a
`ConvexChain`: a convex polygon in order. -/
theorem exists_hull_chain {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    ∃ σ : Fin (hullCount x) → Fin n, Function.Injective σ ∧ ConvexChain (x ∘ σ) ∧
      convexHull ℝ (Set.range (x ∘ σ)) = convexHull ℝ (Set.range x) := by
  classical
  obtain ⟨i₀, q, inH, hq0, hord⟩ := exists_angular_order x hn hx
  have hlex : ∀ a, a < n - 1 → LexAfter (x i₀) (x (q a)) := fun a ha => inH (hq0 ha)
  have hq0' : ∀ a, a < n - 1 → q a ≠ i₀ := fun a ha => hq0 ha
  have hsurj : ∀ i, i ≠ i₀ → ∃ a, a < n - 1 ∧ q a = i := by
    have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (n - 1))
      (t := Finset.univ.erase i₀) (fun a _ => q a)
      (fun a ha => Finset.mem_erase.mpr ⟨hq0' a (Finset.mem_range.mp ha), Finset.mem_univ _⟩)
      (fun a b ha hb h => by
        by_contra hne
        exact q_ne hord hne (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)
      (by simp [Finset.card_erase_of_mem])
    intro i hi
    obtain ⟨a, ha, h⟩ := this i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    exact ⟨a, Finset.mem_range.mp ha, h.symm⟩
  set G₀ := (Finset.range (n - 2)).image fun a => (i₀, q a, q (a + 1))
  have hG₀ : G₀.card = n - 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at h
    by_contra hne
    exact q_ne hord hne (by omega) (by omega) h.2.1
  -- the fan triangles cover the fan
  have hcov₀ : ∀ p, FanCover x i₀ q (Finset.range (n - 1)) p → ∃ t ∈ G₀, p ∈ (triOf x t).toSet := by
    rintro p ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩
    rw [Finset.mem_range] at ha hc
    rw [nxt_range (by omega)] at hpa
    exact ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩, hpa⟩
  obtain ⟨S', G', hsub, hGG, hinv, hcard, hrem, hnr, hcov⟩ :=
    scan hx hlex hord _ (Finset.range (n - 1)) G₀ rfl
      (fun a ha => Finset.mem_range.mp ha) (scanInv_fan hlex hord hq0' hsurj) hcov₀
  obtain ⟨hccw, hdisj, hfan, hhull⟩ := hinv
  have hS' : ∀ a ∈ S', a < n - 1 := fun a ha => Finset.mem_range.mp (hsub ha)
  -- the two ends are never removed
  have h0 : 0 ∈ S' := by
    by_contra h
    obtain ⟨-, ⟨c, -, hc⟩, -⟩ := hrem 0 (Finset.mem_range.mpr (by omega)) h
    omega
  have hlast : n - 2 ∈ S' := by
    by_contra h
    obtain ⟨-, -, ⟨c, hc, hc'⟩⟩ := hrem (n - 2) (Finset.mem_range.mpr (by omega)) h
    have := Finset.mem_range.mp hc
    omega
  have h2 : 2 ≤ S'.card := by
    have : ({0, n - 2} : Finset ℕ) ⊆ S' := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair (by omega)] at this
  have hh := hullCount_eq hn hx hord hq0' hsurj hS' h2 hnr hhull
    (fun b hb hbS => (hrem b (Finset.mem_range.mpr hb) hbS).1)
  rw [hh]
  set m := S'.card with hm
  set e := S'.orderEmbOfFin hm.symm
  have he : ∀ t : Fin m, e t ∈ S' := fun t => S'.orderEmbOfFin_mem hm.symm t
  let σ : Fin (m + 1) → Fin n := fun k =>
    if h : k.val = 0 then i₀ else q (e ⟨k.val - 1, by have := k.isLt; omega⟩)
  have hσs : ∀ (a : ℕ) (ha : a < m), σ ⟨a + 1, by omega⟩ = q (e ⟨a, ha⟩) := by
    intro a ha; simp [σ]
  have hσrange : Set.range (x ∘ σ) =
      insert (x i₀) ((fun a => x (q a)) '' (S' : Set ℕ)) := by
    ext p
    simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k.val = 0
      · left
        have hk' : k = 0 := Fin.ext hk
        subst k
        simp [σ]
      · right
        refine ⟨e ⟨k.val - 1, by have := k.isLt; omega⟩,
          he ⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
        simp only [σ, hk, ↓reduceDIte]
    · intro hp
      rcases hp with hp | ⟨a, ha, hap⟩
      · subst p
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp [σ]
      · have haRange : a ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact ha
        obtain ⟨t, rfl⟩ := Set.mem_range.mp haRange
        refine ⟨⟨t.val + 1, by omega⟩, ?_⟩
        rw [hσs t.val t.isLt]
        exact hap
  have hσhull : convexHull ℝ (Set.range (x ∘ σ)) = convexHull ℝ (Set.range x) := by
    apply Set.Subset.antisymm
    · apply convexHull_mono
      rintro p ⟨k, rfl⟩
      exact ⟨σ k, rfl⟩
    · apply convexHull_min
      · intro p hp
        obtain ⟨i, rfl⟩ := Set.mem_range.mp hp
        rw [hσrange]
        exact hhull i
      · exact convex_convexHull ℝ _
  refine ⟨σ, ?_, ?_, hσhull⟩
  · intro k l hkl
    simp only [σ] at hkl
    split_ifs at hkl with h1 h2 h2
    · exact Fin.ext (by omega)
    · exact absurd hkl.symm (hq0' _ (hS' _ (he _)))
    · exact absurd hkl (hq0' _ (hS' _ (he _)))
    · have : e ⟨k.val - 1, by have := k.isLt; omega⟩ = e ⟨l.val - 1, by have := l.isLt; omega⟩ := by
        by_contra hne
        exact q_ne hord hne (hS' _ (he _)) (hS' _ (he _)) hkl
      have := congrArg Fin.val (e.injective this)
      exact Fin.ext (by simp at this; omega)
  · refine ⟨⟨0, by omega⟩, fun a => if h : a + 1 < m + 1 then ⟨a + 1, h⟩ else ⟨0, by omega⟩,
      ?_, ?_, ?_⟩
    · intro a ha h
      simp only [show a + 1 < m + 1 by omega, ↓reduceDIte, Fin.mk.injEq] at h
      omega
    · intro a b hab hb
      simp only [Function.comp, show a + 1 < m + 1 by omega, show b + 1 < m + 1 by omega,
        ↓reduceDIte]
      rw [hσs a (by omega), hσs b (by omega)]
      simp only [σ, ↓reduceDIte]
      exact hord _ _ (e.strictMono (show (⟨a, by omega⟩ : Fin m) < ⟨b, by omega⟩ from hab))
        (hS' _ (he _))
    · intro a ha
      simp only [Function.comp, show a + 1 < m + 1 by omega, show a + 1 + 1 < m + 1 by omega,
        show a + 2 + 1 < m + 1 by omega, ↓reduceDIte]
      rw [hσs a (by omega), hσs (a + 1) (by omega), hσs (a + 2) (by omega)]
      exact noReflex_convex hord hS' hnr _ (he _) _ (he _) _ (he _)
        (e.strictMono (show (⟨a, by omega⟩ : Fin m) < ⟨a + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))
        (e.strictMono (show (⟨a + 1, by omega⟩ : Fin m) < ⟨a + 2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)))

end ComputationalGeometry
