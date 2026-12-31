import LeanComputationalGeometry.Simplify
import LeanComputationalGeometry.Polygon.Ear

/-!
# When simplifying a ring does not make it cross itself

Douglas–Peucker replaces a run of edges by one chord and only looks at the dropped points of that run. Another
part of the ring may lie in between, and then the result crosses itself: `Examples/SimplifyCrossing.lean`.

* `exists_edge_near`: every point of a chord is within the tolerance of the run of edges it replaces.
* `isSimple_chords`: **if any two edges that are not neighbours are more than twice the tolerance apart, the
  chords form a simple ring**, whenever every dropped point is within the tolerance of its chord. How the
  points were chosen does not matter.
* `isSimple_simplifyRing`: so for Douglas–Peucker.
* `RawPolygon.IsSimple.exists_simplify_isSimple`: **every simple polygon has a positive tolerance up to which
  the result is simple.**

The ring needs four vertices or more and the result three or more. The condition is sufficient, not necessary.
-/

namespace ComputationalGeometry.Simplify

open Point2D Set

/-! ## A chord stays near its run of edges -/

theorem projParam_combo (A B : Point2D) (hAB : A ≠ B) (x y : Point2D) {p q : ℝ} (hpq : p + q = 1) :
    projParam A B (p • x + q • y) = p * projParam A B x + q * projParam A B y := by
  have hd : sqDist B A ≠ 0 := fun h => hAB ((sqDist_eq_zero B A).mp h).symm
  obtain rfl : p = 1 - q := by linarith
  unfold projParam
  field_simp
  simp only [ComputationalGeometry.dot, x_add, y_add, x_smul, y_smul, x_sub, y_sub]
  ring

theorem projParam_left (A B : Point2D) : projParam A B A = 0 := by
  simp [projParam, ComputationalGeometry.dot]

theorem projParam_right {A B : Point2D} (hAB : A ≠ B) : projParam A B B = 1 := by
  have hd : sqDist B A ≠ 0 := fun h => hAB ((sqDist_eq_zero B A).mp h).symm
  unfold projParam
  rw [div_eq_one_iff_eq hd]
  simp only [ComputationalGeometry.dot, sqDist, x_sub, y_sub]
  ring

/-- **Every point of the chord is within the tolerance of an edge of the run that it replaces.** -/
theorem exists_edge_near (V : ℕ → Point2D) {ε : ℝ} (hε : 0 ≤ ε) {a b : ℕ} (hab : a < b)
    (hV : ∀ k, a < k → k < b → ∃ y ∈ segment ℝ (V a) (V b), dist (V k) y ≤ ε) {y : Point2D}
    (hy : y ∈ segment ℝ (V a) (V b)) :
    ∃ e, a ≤ e ∧ e < b ∧ ∃ x ∈ segment ℝ (V e) (V (e + 1)), dist y x ≤ ε := by
  by_cases hAB : V a = V b
  · rw [← hAB, segment_same, mem_singleton_iff] at hy
    exact ⟨a, le_rfl, hab, V a, left_mem_segment ℝ _ _, by rw [hy, dist_self]; exact hε⟩
  have hV' : ∀ k, a ≤ k → k ≤ b → ∃ y ∈ segment ℝ (V a) (V b), dist (V k) y ≤ ε := by
    intro k h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨_, left_mem_segment ℝ _ _, by rw [dist_self]; exact hε⟩
    rcases h2.eq_or_lt with rfl | h2
    · exact ⟨_, right_mem_segment ℝ _ _, by rw [dist_self]; exact hε⟩
    exact hV k h1 h2
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  set τ : ℕ → ℝ := fun k => projParam (V a) (V b) (V k) with hτ
  have hτa : τ a = 0 := projParam_left _ _
  have hτb : τ b = 1 := projParam_right hAB
  obtain ⟨e, he1, he2, h1, h2⟩ : ∃ e, a ≤ e ∧ e < b ∧ τ e ≤ s ∧ s ≤ τ (e + 1) := by
    by_contra hc
    push Not at hc
    have hall : ∀ k, a ≤ k → k < b → τ k ≤ s := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; rw [hτa]; exact hs.1
      | succ k hk ih => intro h; exact (hc k hk (by omega) (ih (by omega))).le
    have := hc (b - 1) (by omega) (by omega) (hall _ (by omega) (by omega))
    rw [show b - 1 + 1 = b by omega, hτb] at this
    exact absurd hs.2 (not_le.mpr this)
  have hmem : s ∈ segment ℝ (τ e) (τ (e + 1)) := by
    rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩
  obtain ⟨p, q, hp, hq, hpq, hs'⟩ := hmem
  refine ⟨e, he1, he2, p • V e + q • V (e + 1), ⟨p, q, hp, hq, hpq, rfl⟩, ?_⟩
  obtain ⟨c, hc, hcd⟩ := hV' e he1 he2.le
  obtain ⟨d, hd, hdd⟩ := hV' (e + 1) (by omega) he2
  have hz : p • c + q • d ∈ segment ℝ (V a) (V b) := convex_segment _ _ hc hd hp hq hpq
  have hpar : projParam (V a) (V b) (p • V e + q • V (e + 1)) = s := by
    rw [projParam_combo _ _ hAB _ _ hpq]; simpa [hτ] using hs'
  have hcl : closestOnSeg (V a) (V b) (p • V e + q • V (e + 1)) = AffineMap.lineMap (V a) (V b) s := by
    rw [closestOnSeg, hpar, clamp01, min_eq_right hs.2, max_eq_right hs.1]
  rw [dist_comm, ← hcl]
  refine (dist_closestOnSeg_le _ _ _ hz).trans ((dist_add_add_le _ _ _ _).trans ?_)
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
  nlinarith

/-- Two segments from `B` that meet elsewhere overlap: one of them holds the other end of the other. -/
theorem mem_or_mem_of_inter {A B C z : Point2D} (h1 : z ∈ segment ℝ A B) (h2 : z ∈ segment ℝ B C)
    (hz : z ≠ B) : A ∈ segment ℝ B C ∨ C ∈ segment ℝ A B := by
  obtain ⟨s, s', hs, hs', hss, rfl⟩ := h1
  obtain ⟨t', t, ht', ht, htt, he⟩ := h2
  obtain rfl : s' = 1 - s := by linarith
  obtain rfl : t' = 1 - t := by linarith
  have hx := congrArg Point2D.x he
  have hy := congrArg Point2D.y he
  simp only [x_add, y_add, x_smul, y_smul] at hx hy
  have hs0 : s ≠ 0 := by rintro rfl; exact hz (by simp)
  have ht0 : t ≠ 0 := by rintro rfl; exact hz (by rw [← he]; simp)
  have hsp := lt_of_le_of_ne hs hs0.symm
  have htp := lt_of_le_of_ne ht ht0.symm
  rcases le_total t s with h | h
  · left
    refine ⟨1 - t / s, t / s, by rw [sub_nonneg, div_le_one hsp]; exact h, by positivity, by ring, ?_⟩
    apply Point2D.ext
    · simp only [x_add, x_smul]; field_simp; linear_combination hx
    · simp only [y_add, y_smul]; field_simp; linear_combination hy
  · right
    refine ⟨s / t, 1 - s / t, by positivity, by rw [sub_nonneg, div_le_one htp]; exact h, by ring, ?_⟩
    apply Point2D.ext
    · simp only [x_add, x_smul]; field_simp; linear_combination -hx
    · simp only [y_add, y_smul]; field_simp; linear_combination -hy

/-! ## The chords of a ring -/

/-- Any two edges of the ring `V 0, …, V N = V 0` that are not neighbours are more than `2 ε` apart. -/
def Separated (V : ℕ → Point2D) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ e f, e + 2 ≤ f → f < N → ¬(e = 0 ∧ f + 1 = N) →
    ∀ x ∈ segment ℝ (V e) (V (e + 1)), ∀ y ∈ segment ℝ (V f) (V (f + 1)), 2 * ε < dist x y

/-- Then a vertex is as far from every edge that does not end in it. -/
theorem Separated.vertex {V : ℕ → Point2D} {N : ℕ} {ε : ℝ} (h : Separated V N ε) (hN : 4 ≤ N)
    (hV : V N = V 0) {k e : ℕ} (hk : k < N) (he : e < N) (h1 : e ≠ k) (h2 : e + 1 ≠ k)
    (h3 : ¬(k = 0 ∧ e + 1 = N)) {x : Point2D} (hx : x ∈ segment ℝ (V e) (V (e + 1))) :
    2 * ε < dist (V k) x := by
  have hl := left_mem_segment ℝ (V k) (V (k + 1))
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · by_cases hw : e = 0 ∧ k + 1 = N
    · have hr := right_mem_segment ℝ (V (k - 1)) (V (k - 1 + 1))
      rw [show k - 1 + 1 = k by omega] at hr
      rw [dist_comm]
      exact h e (k - 1) (by omega) (by omega) (by omega) x hx _ (by
        rw [show k - 1 + 1 = k by omega]; exact hr)
    · rw [dist_comm]; exact h e k (by omega) hk hw x hx _ hl
  · by_cases hn : e = k + 1
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have hr := right_mem_segment ℝ (V (N - 1)) (V (N - 1 + 1))
        rw [dist_comm]
        refine h e (N - 1) (by omega) (by omega) (by omega) x hx _ ?_
        rw [← hV]
        convert hr using 2
        omega
      · refine h (k - 1) e (by omega) he (by omega) _ ?_ x hx
        have hr := right_mem_segment ℝ (V (k - 1)) (V k)
        rwa [show k - 1 + 1 = k by omega]
    · exact h k e (by omega) he h3 _ hl x hx

/-- The ring through the points with the indices `g 0 < g 1 < ⋯`. -/
def chordRing (V : ℕ → Point2D) (m : ℕ) (g : ℕ → ℕ) : RawPolygon := ⟨m, fun i => V (g i)⟩

/-- **The chords form a simple ring** if the edges that are not neighbours are more than twice the tolerance
apart and every dropped point is within the tolerance of its chord. -/
theorem isSimple_chords {V : ℕ → Point2D} {N m : ℕ} {g : ℕ → ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : 4 ≤ N)
    (hV : V N = V 0) (hsep : Separated V N ε) (hm : 3 ≤ m) (hg0 : g 0 = 0) (hgm : g m = N)
    (hg : ∀ i j, i < j → j ≤ m → g i < g j)
    (hnear : ∀ i < m, ∀ k, g i < k → k < g (i + 1) →
      ∃ y ∈ segment ℝ (V (g i)) (V (g (i + 1))), dist (V k) y ≤ ε) :
    (chordRing V m g).IsSimple := by
  have hle : ∀ i j, i ≤ j → j ≤ m → g i ≤ g j := fun i j h h' => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hg i j h h').le
  have hnx : ∀ i (hi : i < m), (chordRing V m g).edge ⟨i, hi⟩ = ⟨V (g i), V (g (i + 1))⟩ := by
    intro i hi
    have hv := (chordRing V m g).val_next ⟨i, hi⟩
    change ((chordRing V m g).next ⟨i, hi⟩).val = (i + 1) % m at hv
    unfold RawPolygon.edge
    congr 1
    change V (g ((chordRing V m g).next ⟨i, hi⟩).val) = _
    rw [hv]
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i + 1 = m by omega, Nat.mod_self, hg0, hgm, hV]
  have hch : ∀ i < m, ∀ y ∈ segment ℝ (V (g i)) (V (g (i + 1))),
      ∃ e, g i ≤ e ∧ e < g (i + 1) ∧ ∃ x ∈ segment ℝ (V e) (V (e + 1)), dist y x ≤ ε := fun i hi y hy =>
    exists_edge_near V hε (hg i (i + 1) (by omega) hi) (hnear i hi) hy
  -- a kept vertex is not on a chord that does not end in it
  have hoff : ∀ k < N, ∀ i < m, (∀ e, g i ≤ e → e < g (i + 1) → e ≠ k ∧ e + 1 ≠ k ∧ ¬(k = 0 ∧ e + 1 = N)) →
      V k ∉ segment ℝ (V (g i)) (V (g (i + 1))) := by
    intro k hk i hi hne hmem
    obtain ⟨e, h1, h2, x, hx, hd⟩ := hch i hi _ hmem
    obtain ⟨n1, n2, n3⟩ := hne e h1 h2
    have := hsep.vertex hN hV hk (h2.trans_le (hgm ▸ hle (i + 1) m hi le_rfl)) n1 n2 n3 hx
    linarith
  have hnd : ∀ i < m, V (g i) ≠ V (g (i + 1)) := by
    intro i hi he
    have h1 := hg i (i + 1) (by omega) hi
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · have h2 := hg (i + 1) m h le_rfl
      by_cases hw : g i = 0 ∧ g (i + 1) + 1 = N
      · have hr := right_mem_segment ℝ (V (g (i + 1) - 1)) (V (g (i + 1) - 1 + 1))
        have := hsep.vertex hN hV (k := g i) (e := g (i + 1) - 1) (by omega) (by omega) (by omega) (by omega)
          (by omega) hr
        rw [show g (i + 1) - 1 + 1 = g (i + 1) by omega, he, dist_self] at this
        linarith
      · have := hsep.vertex hN hV (k := g i) (e := g (i + 1)) (by omega) (by omega) (by omega) (by omega) hw
          (left_mem_segment ℝ _ _)
        rw [he, dist_self] at this
        linarith
    · obtain rfl : i + 1 = m := by omega
      have h2 := hg 0 1 (by omega) (by omega)
      have h3 := hg 1 i (by omega) (by omega)
      have := hsep.vertex hN hV (k := g i) (e := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
        (left_mem_segment ℝ _ _)
      rw [he, hgm, hV, dist_self] at this
      linarith
  have hfar : ∀ i j, i + 2 ≤ j → j < m → ¬(i = 0 ∧ j + 1 = m) →
      Disjoint (segment ℝ (V (g i)) (V (g (i + 1)))) (segment ℝ (V (g j)) (V (g (j + 1)))) := by
    intro i j hij hj hw
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨e, e1, e2, x, hx, hxd⟩ := hch i (by omega) z hz1
    obtain ⟨f, f1, f2, y, hy, hyd⟩ := hch j hj z hz2
    have g1 := hg (i + 1) j (by omega) (by omega)
    have g2 := hle (j + 1) m hj le_rfl
    have := hsep e f (by omega) (by omega) (by
      rintro ⟨rfl, hf⟩
      apply hw
      constructor
      · by_contra h0
        have := hg 0 i (by omega) (by omega)
        omega
      · by_contra h0
        have := hg (j + 1) m (by omega) le_rfl
        omega) x hx y hy
    have := dist_triangle_left x y z
    linarith
  have hadj : ∀ i j, i < m → j < m → (j = i + 1 ∨ (i + 1 = m ∧ j = 0)) →
      segment ℝ (V (g i)) (V (g (i + 1))) ∩ segment ℝ (V (g j)) (V (g (j + 1))) = {V (g j)} := by
    intro i j hi hj hij
    have hB : V (g (i + 1)) = V (g j) := by
      rcases hij with rfl | ⟨h, rfl⟩
      · rfl
      · rw [h, hgm, hg0, hV]
    apply Subset.antisymm
    · rintro z ⟨h1, h2⟩
      by_contra hz
      rw [hB] at h1
      have gi := hg i (i + 1) (by omega) hi
      have gj := hg j (j + 1) (by omega) hj
      rcases mem_or_mem_of_inter h1 h2 hz with h | h
      · refine hoff (g i) (gi.trans_le (hgm ▸ hle _ _ hi le_rfl)) j hj ?_ h
        intro e he1 he2
        rcases hij with rfl | ⟨h', rfl⟩
        · refine ⟨by omega, by omega, ?_⟩
          rintro ⟨h0, h1⟩
          have hi0 : i = 0 := by
            by_contra hc
            have := hg 0 i (by omega) (by omega)
            omega
          have := hg (i + 1 + 1) m (by omega) le_rfl
          omega
        · have := hg (0 + 1) i (by omega) (by omega)
          exact ⟨by omega, by omega, by omega⟩
      · rw [← hB] at h
        rcases hij with rfl | ⟨h', rfl⟩
        · have gg := hle (i + 1 + 1) m hj le_rfl
          rcases gg.eq_or_lt with hc | hc
          · have hi0 : i ≠ 0 := by
              rintro rfl
              have := hg (0 + 1 + 1) m (by omega) le_rfl
              omega
            have := hg 0 i (by omega) (by omega)
            rw [hc, hgm, hV] at h
            refine hoff 0 (by omega) i hi (fun e he1 he2 => ⟨by omega, by omega, by omega⟩) h
          · exact hoff _ (by omega) i hi (fun e he1 he2 => ⟨by omega, by omega, by omega⟩) h
        · have := hg (0 + 1) i (by omega) (by omega)
          have hN' : g (i + 1) = N := by rw [h', hgm]
          rw [hg0] at gj
          exact hoff _ (by omega) i hi (fun e he1 he2 => ⟨by omega, by omega, by omega⟩) h
    · rintro z rfl
      exact ⟨hB ▸ right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have hval : ∀ i : Fin m, ((chordRing V m g).next i).val = (i.val + 1) % m :=
    (chordRing V m g).val_next
  have hval' : ∀ i : Fin m, (((chordRing V m g).next i).val = i.val + 1 ∧ i.val + 1 < m) ∨
      (i.val + 1 = m ∧ ((chordRing V m g).next i).val = 0) := by
    intro i
    have := hval i
    rcases Nat.lt_or_ge (i.val + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h] at this; exact Or.inl ⟨this, h⟩
    · have hi := i.isLt
      have h' : i.val + 1 = m := by omega
      rw [h', Nat.mod_self] at this; exact Or.inr ⟨h', this⟩
  refine ⟨hm, fun i => ?_, fun i => ?_, fun i j hij hij' hji => ?_⟩
  · rw [hnx i.val i.isLt]; exact hnd i i.isLt
  · have hj := ((chordRing V m g).next i).isLt
    rw [hnx i.val i.isLt, hnx _ hj]
    exact hadj i _ i.isLt hj ((hval' i).imp And.left id)
  · rw [hnx i.val i.isLt, hnx j.val j.isLt]
    have hi := i.isLt
    have hj := j.isLt
    change i.val < m at hi
    change j.val < m at hj
    have n1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have n2 : ((chordRing V m g).next i).val ≠ j.val := fun h => hij' (Fin.ext h)
    have n3 : ((chordRing V m g).next j).val ≠ i.val := fun h => hji (Fin.ext h)
    have v1 := hval' i
    have v2 := hval' j
    rcases lt_or_gt_of_ne n1 with h | h
    · exact hfar i j (by omega) hj (by omega)
    · exact (hfar j i (by omega) hi (by omega)).symm

/-! ## Douglas–Peucker on a ring -/

/-- The indices kept in the ring `V 0, …, V N = V 0`: the start and what Douglas–Peucker keeps. -/
noncomputable def ringKept (V : ℕ → Point2D) (N : ℕ) (ε : ℝ) : Finset ℕ :=
  insert 0 (kept (chordSqDist V) (ε ^ 2) 0 N)

/-- The simplified ring. -/
noncomputable def simplifyRing (V : ℕ → Point2D) (N : ℕ) (ε : ℝ) : RawPolygon :=
  ⟨(ringKept V N ε).card, fun i => V ((ringKept V N ε).orderEmbOfFin rfl i)⟩

/-- **Douglas–Peucker keeps the ring simple** if the edges that are not neighbours are more than twice the
tolerance apart. -/
theorem isSimple_simplifyRing {V : ℕ → Point2D} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : 4 ≤ N)
    (hV : V N = V 0) (hsep : Separated V N ε) (hm : 3 ≤ (simplifyRing V N ε).n) :
    (simplifyRing V N ε).IsSimple := by
  set K := ringKept V N ε with hK
  change 3 ≤ K.card at hm
  set g : ℕ → ℕ := fun i => if h : i < K.card then K.orderEmbOfFin rfl ⟨i, h⟩ else N with hg
  have hgv : ∀ i (h : i < K.card), g i = K.orderEmbOfFin rfl ⟨i, h⟩ := fun i h => dite_eq_left h
  have hgm : g K.card = N := dite_eq_right (lt_irrefl _)
  have hin : ∀ i, i < K.card → g i ∈ K := fun i h => by rw [hgv i h]; exact K.orderEmbOfFin_mem rfl _
  have hmem : ∀ k ∈ K, k = 0 ∨ k ∈ kept (chordSqDist V) (ε ^ 2) 0 N := fun k hk => Finset.mem_insert.mp hk
  have hlt : ∀ k ∈ K, k < N := fun k hk => by
    rcases hmem k hk with rfl | h
    · omega
    · exact (lt_of_mem_kept _ h).2
  have hsur : ∀ k ∈ K, ∃ i < K.card, g i = k := fun k hk => by
    have : k ∈ Set.range (K.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hk
    obtain ⟨i, hi⟩ := this
    exact ⟨i, i.isLt, by rw [hgv i i.isLt]; exact hi⟩
  have hmono : ∀ i j, i < j → j ≤ K.card → g i < g j := by
    intro i j hij hj
    rcases hj.eq_or_lt with rfl | hj
    · rw [hgm]; exact hlt _ (hin i hij)
    · rw [hgv i (hij.trans hj), hgv j hj]
      exact (K.orderEmbOfFin rfl).strictMono hij
  have hg0 : g 0 = 0 := by
    obtain ⟨i, hi, h⟩ := hsur 0 (Finset.mem_insert_self _ _)
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact h
    · have := hmono 0 i h0 hi.le
      omega
  have key := isSimple_chords hε hN hV hsep hm hg0 hgm hmono (by
    intro i hi k hk1 hk2
    -- no kept index lies strictly between two neighbours
    have hgap : ∀ x ∈ K, ¬(g i < x ∧ x < g (i + 1)) := by
      rintro x hx ⟨h1, h2⟩
      obtain ⟨j, hj, rfl⟩ := hsur x hx
      rcases Nat.lt_or_ge i j with h | h
      · rcases (show i + 1 ≤ j from h).eq_or_lt with h' | h'
        · rw [h'] at h2; exact lt_irrefl _ h2
        · exact absurd (hmono _ _ h' hj.le) h2.asymm
      · rcases h.eq_or_lt with rfl | h
        · exact lt_irrefl _ h1
        · exact absurd (hmono _ _ h hi.le) h1.asymm
    have hkN : k < N := hk2.trans_le (by
      rcases (show i + 1 ≤ K.card from hi).eq_or_lt with h | h
      · rw [h, hgm]
      · exact (hlt _ (hin _ h)).le)
    have hkK : k ∉ kept (chordSqDist V) (ε ^ 2) 0 N := fun h =>
      hgap k (Finset.mem_insert_of_mem h) ⟨hk1, hk2⟩
    obtain ⟨p, q, hp, hq, hpk, hkq, hno, y, hy, hd⟩ := dist_segment_le V hε (by omega : 0 < k) hkN hkK
    have hpK : p ∈ K := Finset.mem_insert.mpr hp
    have hpe : p = g i := by
      have h1 : p ≤ g i := by
        by_contra h
        exact hgap p hpK ⟨by omega, by omega⟩
      by_contra h
      rcases hmem _ (hin i hi) with h' | h'
      · omega
      · exact hno _ h' ⟨by omega, by omega⟩
    have hqe : q = g (i + 1) := by
      have h1 : g (i + 1) ≤ q := by
        rcases hq with rfl | hq
        · rcases (show i + 1 ≤ K.card from hi).eq_or_lt with h | h
          · rw [h, hgm]
          · exact (hlt _ (hin _ h)).le
        · by_contra h
          exact hgap q (Finset.mem_insert_of_mem hq) ⟨by omega, by omega⟩
      by_contra h
      rcases (show i + 1 ≤ K.card from hi).eq_or_lt with h' | h'
      · rw [h', hgm] at h1 h
        rcases hq with rfl | hq
        · exact h rfl
        · have := (lt_of_mem_kept _ hq).2
          omega
      · rcases hmem _ (hin _ h') with h'' | h''
        · omega
        · exact hno _ h'' ⟨by omega, by omega⟩
    exact ⟨y, hpe ▸ hqe ▸ hy, hd⟩)
  have he : chordRing V K.card g = simplifyRing V N ε := by
    unfold chordRing simplifyRing
    congr 1
    funext i
    rw [hgv i.val i.isLt]
  exact he ▸ key

end ComputationalGeometry.Simplify

namespace ComputationalGeometry.RawPolygon

open Set Filter Topology Simplify

variable (P : RawPolygon)

/-- The vertices counted on around the ring. -/
noncomputable def around (k : ℕ) : Point2D :=
  if h : 0 < P.n then P.vertex ⟨k % P.n, Nat.mod_lt _ h⟩ else 0

theorem segment_around {k : ℕ} (hk : k < P.n) :
    segment ℝ (P.around k) (P.around (k + 1)) = (P.edge ⟨k, hk⟩).toSet := by
  have h0 : 0 < P.n := by omega
  have h1 : P.around k = P.vertex ⟨k, hk⟩ := by
    rw [around, dite_eq_left h0]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)
  have h2 : P.around (k + 1) = P.vertex (P.next ⟨k, hk⟩) := by
    rw [around, dite_eq_left h0]; congr 1; exact Fin.ext (P.val_next ⟨k, hk⟩).symm
  rw [h1, h2]; rfl

/-- **Every simple polygon has a positive tolerance up to which Douglas–Peucker keeps it simple**, as long as
three points or more are left. -/
theorem IsSimple.exists_simplify_isSimple (hP : P.IsSimple) (h4 : 4 ≤ P.n) :
    ∃ δ > 0, ∀ ε, 0 ≤ ε → ε ≤ δ → 3 ≤ (simplifyRing P.around P.n ε).n →
      (simplifyRing P.around P.n ε).IsSimple := by
  have hpair : ∀ i j : Fin P.n, ∀ᶠ δ : ℝ in 𝓝[>] 0, i.val + 2 ≤ j.val → ¬(i.val = 0 ∧ j.val + 1 = P.n) →
      ∀ x ∈ (P.edge i).toSet, ∀ y ∈ (P.edge j).toSet, 2 * δ < dist x y := by
    intro i j
    by_cases h : i.val + 2 ≤ j.val ∧ ¬(i.val = 0 ∧ j.val + 1 = P.n)
    · have hj := j.isLt
      have hd := hP.nonadjacent_disjoint i j (fun e => by have := congrArg Fin.val e; omega)
        (fun e => by
          have := congrArg Fin.val e
          rw [P.val_next, Nat.mod_eq_of_lt (by omega)] at this; omega)
        (fun e => by
          have := congrArg Fin.val e
          rw [P.val_next] at this
          rcases Nat.lt_or_ge (j.val + 1) P.n with h' | h'
          · rw [Nat.mod_eq_of_lt h'] at this; omega
          · rw [show j.val + 1 = P.n by omega, Nat.mod_self] at this; omega)
      have hc : ∀ s : Segment, IsCompact s.toSet := fun s => by
        change IsCompact (segment ℝ s.p s.q)
        rw [segment_eq_image_lineMap]
        exact isCompact_Icc.image AffineMap.lineMap_continuous
      obtain ⟨δ, hδ, hdis⟩ := hd.exists_thickenings (hc _) (hc _).isClosed
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by positivity)] with t ht _ _ x hx y hy
      by_contra hlt
      have hxy : dist y x < δ := by rw [dist_comm]; linarith [ht.2, not_lt.mp hlt]
      exact disjoint_left.mp hdis (Metric.mem_thickening_iff.mpr ⟨x, hx, hxy⟩)
        (Metric.self_subset_thickening hδ _ hy)
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨δ, hδ, hpos⟩ := ((eventually_all.mpr fun i => eventually_all.mpr (hpair i)).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun ε h0 hε h3 => isSimple_simplifyRing h0 h4 ?_ ?_ h3⟩
  · rw [around, around, dite_eq_left (by omega), dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by simp)
  · intro e f hef hf hw x hx y hy
    rw [P.segment_around (by omega)] at hx
    rw [P.segment_around hf] at hy
    have := hδ ⟨e, by omega⟩ ⟨f, hf⟩ hef hw x hx y hy
    linarith

end ComputationalGeometry.RawPolygon
