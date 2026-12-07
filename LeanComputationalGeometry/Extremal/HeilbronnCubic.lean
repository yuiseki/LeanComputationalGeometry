import LeanComputationalGeometry.Extremal.HeilbronnHull
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cubic ear bound (`32 / h³`) and finite Heilbronn square upper bounds (`N = 9..35`)

For a strictly convex `h`-gon (`h ≥ 3`) inside the unit square `[0, 1]²`,
some triple of consecutive vertices (an ear) spans a triangle of area at most
`32 / h³`. Combined with the hull triangulation bound `1 / (2n - h - 2)` from
`Extremal/HeilbronnHull.lean`, this gives sharper upper bounds on the unit-square
Heilbronn constant `H(n)` for all `9 ≤ n ≤ 35`.

## Mathematical source and provenance

- Mathematical source: Theorem 1.1 of S. Trela, *"The smallest vertex triangle in
  a fixed polygon"*, arXiv:2611.33233, together with the hull-triangulation count
  `2n - h - 2` (`HeilbronnHull.le_of_hullCount`).
- Independent implementation: implemented independently in Lean 4 using this
  library's `StrictlyConvexSeq`, `l1_perimeter_le`, `no_valley`, `ConvexChain`,
  and `Heilbronn` infrastructure; no code was copied from any supplementary Lean
  development.
- AI provenance: proof route and implementation prepared with AI assistance
  (Google Gemini) under direction of `yuiseki`.

## Proof outline

1. Define edge vectors `edgeVec V i = V (i + 1) - V i`, positive `L¹` lengths
   `edgeL1 V i = l1 (edgeVec V i)`, unit-`L¹` directions `edgeDir V i`, and
   adjacent direction determinants `dirDet V i = cross (edgeDir V i) (edgeDir V (i + 1))`.
2. Show `0 < dirDet V i` from consecutive left turns (`rotSeq_convex`).
3. Using unimodality of the `y`-coordinate along a strictly convex polygon
   (`exists_y_monotone_split`), prove the winding-once bound `∑ i, dirDet V i ≤ 4`
   by splitting the `L¹` unit diamond into upper and lower semicircles and
   telescoping `x`-differences (`sum_dirDet_le_four`).
4. Combine `∑ edgeL1 V i ≤ 4` (`l1_perimeter_le`), `∑ edgeL1 V (i + 1) ≤ 4`,
   and `∑ dirDet V i ≤ 4` into `∑ (ℓᵢ + ℓᵢ₊₁ + qᵢ) ≤ 12`, pick an index `i`
   at or below the average `12 / h`, and apply three-variable AM-GM to obtain
   `area(V i, V (i+1), V (i+2)) = ℓᵢ ℓᵢ₊₁ qᵢ / 2 ≤ 32 / h³`
   (`exists_small_ear_cubic`).
5. Connect to `HeilbronnHull` (`square_le_hull_cubic`,
   `square_upperBound_hull_cubic`) and bridge to Leaps in Bounds'
   `SquareRadicalUpperBound` form (`square_radical_upper_cubic_9` .. `_35`).
-/

namespace ComputationalGeometry

open Point2D Finset

/-! ## Step 1A: Edge vectors, L1 lengths, normalized directions, and determinants -/

/-- Edge vector `V (i + 1) - V i` around a closed polygon. -/
def edgeVec {h : ℕ} [NeZero h] (V : Fin h → Point2D) (i : Fin h) : Point2D :=
  V (i + 1) - V i

/-- L1 length of edge `i` around a closed polygon. -/
def edgeL1 {h : ℕ} [NeZero h] (V : Fin h → Point2D) (i : Fin h) : ℝ :=
  l1 (edgeVec V i)

/-- Edge direction normalized to unit L1 norm. -/
noncomputable def edgeDir {h : ℕ} [NeZero h] (V : Fin h → Point2D) (i : Fin h) : Point2D :=
  (edgeL1 V i)⁻¹ • edgeVec V i

/-- Determinant `cross uᵢ uᵢ₊₁` of consecutive L1-normalized edge directions. -/
noncomputable def dirDet {h : ℕ} [NeZero h] (V : Fin h → Point2D) (i : Fin h) : ℝ :=
  cross (edgeDir V i) (edgeDir V (i + 1))

private def rotIdx (h : ℕ) [NeZero h] (s : Fin h) (k : ℕ) : Fin h :=
  ⟨(k + s.val) % h, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne h))⟩

private theorem rotSeq_eq_rotIdx {h : ℕ} [NeZero h] (V : Fin h → Point2D) (s : Fin h) (k : ℕ) :
    rotSeq V s k = V (rotIdx h s k) := rfl

private theorem rotIdx_succ {h : ℕ} [NeZero h] (hh : 3 ≤ h) (s : Fin h) (k : ℕ) :
    rotIdx h s (k + 1) = rotIdx h s k + 1 := by
  ext
  simp only [rotIdx, Fin.val_add, Fin.val_one']
  have h1 : 1 % h = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_add_mod, show k + 1 + s.val = k + s.val + 1 by ring]

private theorem rotIdx_add_two {h : ℕ} [NeZero h] (hh : 3 ≤ h) (s : Fin h) (k : ℕ) :
    rotIdx h s (k + 2) = rotIdx h s k + 1 + 1 := by
  rw [show k + 2 = (k + 1) + 1 by ring, rotIdx_succ hh, rotIdx_succ hh]

private theorem rotIdx_self_val {h : ℕ} [NeZero h] (i : Fin h) :
    rotIdx h i 0 = i := by
  ext
  simp [rotIdx, Nat.mod_eq_of_lt i.isLt]

private theorem rotIdx_h_eq_zero {h : ℕ} [NeZero h] (s : Fin h) :
    rotIdx h s h = rotIdx h s 0 := by
  ext
  simp [rotIdx, Nat.add_mod_left]

private theorem rotIdx_fin_eq {h : ℕ} [NeZero h] (s i : Fin h) :
    rotIdx h s i.val = i + s := by
  ext
  simp [rotIdx, Fin.val_add]

theorem edgeL1_pos {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) : 0 < edgeL1 V i := by
  have hne : i ≠ i + 1 := (fin_three_consecutive hh i).1
  have hvne : V (i + 1) ≠ V i := (hV.injective hh).ne hne.symm
  have hdne : edgeVec V i ≠ 0 := sub_ne_zero.mpr hvne
  rcases lt_or_ge 0 (edgeL1 V i) with hpos | hnonpos
  · exact hpos
  · exfalso
    have hnn : 0 ≤ edgeL1 V i := l1_nonneg _
    have hzero : edgeL1 V i = 0 := le_antisymm hnonpos hnn
    unfold edgeL1 l1 at hzero
    have hx : (edgeVec V i).x = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (edgeVec V i).y]) (abs_nonneg _))
    have hy : (edgeVec V i).y = 0 :=
      abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (edgeVec V i).x]) (abs_nonneg _))
    exact hdne (Point2D.ext (by simp [hx]) (by simp [hy]))

theorem l1_edgeDir {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) : l1 (edgeDir V i) = 1 := by
  have hℓ := edgeL1_pos hh hV i
  have hinv : 0 < (edgeL1 V i)⁻¹ := inv_pos.mpr hℓ
  unfold edgeDir l1
  simp only [x_smul, y_smul, abs_mul, abs_of_pos hinv]
  have hL : |(edgeVec V i).x| + |(edgeVec V i).y| = edgeL1 V i := rfl
  calc (edgeL1 V i)⁻¹ * |(edgeVec V i).x| + (edgeL1 V i)⁻¹ * |(edgeVec V i).y|
      = (edgeL1 V i)⁻¹ * (|(edgeVec V i).x| + |(edgeVec V i).y|) := by ring
    _ = (edgeL1 V i)⁻¹ * edgeL1 V i := by rw [hL]
    _ = 1 := inv_mul_cancel₀ hℓ.ne'

theorem orient_consecutive_pos {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) :
    0 < orient (V i) (V (i + 1)) (V (i + 1 + 1)) := by
  have h0 : V i = rotSeq V i 0 := by
    rw [rotSeq_eq_rotIdx, rotIdx_self_val]
  have h1 : V (i + 1) = rotSeq V i 1 := by
    rw [rotSeq_eq_rotIdx, show (1 : ℕ) = 0 + 1 from rfl, rotIdx_succ hh, rotIdx_self_val]
  have h2 : V (i + 1 + 1) = rotSeq V i 2 := by
    rw [rotSeq_eq_rotIdx, show (2 : ℕ) = 0 + 2 from rfl, rotIdx_add_two hh, rotIdx_self_val]
  rw [h0, h1, h2]
  exact rotSeq_convex hV i (by omega) (by omega) (by omega)

theorem orient_consecutive_eq {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) :
    orient (V i) (V (i + 1)) (V (i + 1 + 1)) = edgeL1 V i * edgeL1 V (i + 1) * dirDet V i := by
  have h0 : edgeL1 V i ≠ 0 := (edgeL1_pos hh hV i).ne'
  have h1 : edgeL1 V (i + 1) ≠ 0 := (edgeL1_pos hh hV (i + 1)).ne'
  have hcross : orient (V i) (V (i + 1)) (V (i + 1 + 1)) =
      cross (edgeVec V i) (edgeVec V (i + 1)) := by
    simp only [orient_def, cross, edgeVec, x_sub, y_sub]
    ring
  rw [hcross]
  unfold dirDet edgeDir
  rw [cross_smul_left, cross_smul_right]
  field_simp [h0, h1]

theorem dirDet_pos {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) : 0 < dirDet V i := by
  have hor := orient_consecutive_pos hh hV i
  rw [orient_consecutive_eq hh hV i] at hor
  have h0 := edgeL1_pos hh hV i
  have h1 := edgeL1_pos hh hV (i + 1)
  exact pos_of_mul_pos_right hor (mul_pos h0 h1).le

/-! ## Step 1B: Winding-once bound `∑ i, dirDet V i ≤ 4` -/

theorem cross_le_sub_x_of_upper {u v : Point2D} (hu : l1 u = 1) (hv : l1 v = 1)
    (huy : 0 ≤ u.y) (hvy : 0 ≤ v.y) (hc : 0 < cross u v) :
    cross u v ≤ u.x - v.x := by
  unfold l1 at hu hv
  rw [abs_of_nonneg huy] at hu
  rw [abs_of_nonneg hvy] at hv
  unfold cross at hc ⊢
  rcases le_total 0 u.x with hux | hux <;> rcases le_total 0 v.x with hvx | hvx
  · rw [abs_of_nonneg hux] at hu
    rw [abs_of_nonneg hvx] at hv
    nlinarith
  · rw [abs_of_nonneg hux] at hu
    rw [abs_of_nonpos hvx] at hv
    nlinarith
  · rw [abs_of_nonpos hux] at hu
    rw [abs_of_nonneg hvx] at hv
    nlinarith
  · rw [abs_of_nonpos hux] at hu
    rw [abs_of_nonpos hvx] at hv
    nlinarith

theorem cross_le_sub_x_of_lower {u v : Point2D} (hu : l1 u = 1) (hv : l1 v = 1)
    (huy : u.y ≤ 0) (hvy : v.y ≤ 0) (hc : 0 < cross u v) :
    cross u v ≤ v.x - u.x := by
  have h1 : l1 (-u) = 1 := by simpa [l1] using hu
  have h2 : l1 (-v) = 1 := by simpa [l1] using hv
  have h3 : 0 < cross (-u) (-v) := by simpa [cross] using hc
  have h := cross_le_sub_x_of_upper h1 h2 (by simp; linarith) (by simp; linarith) h3
  simp only [cross, x_neg, y_neg] at h
  unfold cross
  linarith

theorem cross_le_add_x_add_two_of_upper_lower {u v : Point2D} (hu : l1 u = 1) (hv : l1 v = 1)
    (huy : 0 ≤ u.y) (hvy : v.y ≤ 0) :
    cross u v ≤ u.x + v.x + 2 := by
  unfold l1 at hu hv
  rw [abs_of_nonneg huy] at hu
  rw [abs_of_nonpos hvy] at hv
  unfold cross
  rcases le_total 0 u.x with hux | hux <;> rcases le_total 0 v.x with hvx | hvx
  · rw [abs_of_nonneg hux] at hu
    rw [abs_of_nonneg hvx] at hv
    nlinarith
  · rw [abs_of_nonneg hux] at hu
    rw [abs_of_nonpos hvx] at hv
    nlinarith
  · rw [abs_of_nonpos hux] at hu
    rw [abs_of_nonneg hvx] at hv
    nlinarith
  · rw [abs_of_nonpos hux] at hu
    rw [abs_of_nonpos hvx] at hv
    nlinarith

theorem cross_le_two_sub_add_x_of_lower_upper {u v : Point2D} (hu : l1 u = 1) (hv : l1 v = 1)
    (huy : u.y ≤ 0) (hvy : 0 ≤ v.y) :
    cross u v ≤ 2 - u.x - v.x := by
  have h1 : l1 (-u) = 1 := by simpa [l1] using hu
  have h2 : l1 (-v) = 1 := by simpa [l1] using hv
  have h := cross_le_add_x_add_two_of_upper_lower h1 h2 (by simp; linarith) (by simp; linarith)
  simp only [cross, x_neg, y_neg] at h
  unfold cross
  linarith

/-- Starting at a minimum-`y` vertex `s`, the `y`-coordinates of a strictly convex
`h`-gon rise to a maximum at `M` (`1 ≤ M < h`) and then fall back to `V s`. -/
theorem exists_y_monotone_split {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) :
    ∃ (s : Fin h) (M : ℕ), 1 ≤ M ∧ M < h ∧
      (∀ k, k < M → 0 ≤ (rotSeq V s (k + 1) - rotSeq V s k).y) ∧
      (∀ k, M ≤ k → k < h → (rotSeq V s (k + 1) - rotSeq V s k).y ≤ 0) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image Finset.univ (fun i : Fin h => (V i).y)
    Finset.univ_nonempty
  set W := rotSeq V s
  set w : ℕ → ℝ := fun k => lf 0 1 (W k)
  have hpos : 0 < h := by omega
  have hsl := s.isLt
  have hW0 : W 0 = V s := by simp [W, rotSeq, Nat.mod_eq_of_lt hsl]
  have hWh : W h = V s := by
    simp only [W, rotSeq]
    congr 1
    ext
    simp [Nat.add_mod_left, Nat.mod_eq_of_lt hsl]
  have hw0 : ∀ k, w k = (W k).y := fun k => by simp [w, lf]
  have hmin : ∀ k, k < h → w 0 ≤ w k := fun k hk => by
    rw [hw0 0, hw0 k, hW0]
    exact hs (rotIdx h s k) (Finset.mem_univ _)
  have hwn : w h = w 0 := by simp [w, hW0, hWh]
  have hv : ∀ a b c, 1 ≤ a → a < b → b < c → c < h → min (w a) (w c) ≤ w b := by
    intro a b c ha hab hbc hc
    exact no_valley 0 1 (O := W 0)
      (rotSeq_convex hV s (show 0 < a by omega) hab (by omega))
      (rotSeq_convex hV s (show 0 < b by omega) hbc hc)
      (rotSeq_convex hV s (show 0 < a by omega) (hab.trans hbc) hc)
      (rotSeq_convex hV s hab hbc hc) (hmin a (by omega)) (hmin c hc)
  obtain ⟨M, hM_mem, hmax⟩ :=
    Finset.exists_max_image (Finset.range h) w ⟨0, Finset.mem_range.mpr hpos⟩
  have hM : M < h := Finset.mem_range.mp hM_mem
  have hmax' : ∀ k, k < h → w k ≤ w M := fun k hk => hmax k (Finset.mem_range.mpr hk)
  have hup : ∀ k, k < M → w k ≤ w (k + 1) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hmin 1 (by omega)
    · rcases Nat.lt_or_ge (k + 1) M with hlt | hge
      · have := hv k (k + 1) M hk0 (by omega) hlt hM
        rwa [min_eq_left (hmax' k (by omega))] at this
      · have : k + 1 = M := by omega
        rw [this]
        exact hmax' k (by omega)
  have hdown : ∀ k, M ≤ k → k < h → w (k + 1) ≤ w k := by
    intro k hk hkh
    rcases Nat.lt_or_ge (k + 1) h with hlt | hge
    · rcases Nat.eq_or_lt_of_le hk with rfl | hkgt
      · exact hmax' (M + 1) hlt
      · rcases Nat.eq_zero_or_pos M with hM0 | hM0
        · have := hmax' (k + 1) hlt
          rw [hM0] at this
          linarith [hmin k hkh]
        · have := hv M k (k + 1) hM0 hkgt (by omega) hlt
          rwa [min_eq_right (hmax' (k + 1) hlt)] at this
    · have : k + 1 = h := by omega
      rw [this, hwn]
      exact hmin k hkh
  have hM1 : 1 ≤ M := by
    by_contra hM0
    have hMzero : M = 0 := by omega
    have hle1 : w 1 ≤ w 0 := by simpa [hMzero] using hdown 0 (by omega) hpos
    have hge1 : w 0 ≤ w 1 := hmin 1 (by omega)
    have hle2 : w 2 ≤ w 1 := by simpa [hMzero] using hdown 1 (by omega) (by omega)
    have hge2 : w 0 ≤ w 2 := hmin 2 (by omega)
    have hw1 : w 1 = w 0 := le_antisymm hle1 hge1
    have hw2 : w 2 = w 0 := le_antisymm (hle2.trans hle1) hge2
    have hor := rotSeq_convex hV s (a := 0) (b := 1) (c := 2) (by omega) (by omega) (by omega)
    simp only [W] at hw0
    have hy1 : (rotSeq V s 1).y = (rotSeq V s 0).y := by rw [← hw0 1, ← hw0 0, hw1]
    have hy2 : (rotSeq V s 2).y = (rotSeq V s 0).y := by rw [← hw0 2, ← hw0 0, hw2]
    simp only [orient_def, hy1, hy2, sub_self, mul_zero] at hor
    linarith
  refine ⟨s, M, hM1, hM, ?_, ?_⟩
  · intro k hk
    rw [y_sub, ← hw0 (k + 1), ← hw0 k]
    exact sub_nonneg.mpr (hup k hk)
  · intro k hk hkh
    rw [y_sub, ← hw0 (k + 1), ← hw0 k]
    exact sub_nonpos.mpr (hdown k hk hkh)

/-- **Winding-once bound on direction determinants.** For any strictly convex
`h`-gon (`h ≥ 3`), the consecutive normalized direction determinants sum to at
most `4`. -/
theorem sum_dirDet_le_four {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) : ∑ i : Fin h, dirDet V i ≤ 4 := by
  obtain ⟨s, M, hM1, hMh, hup, hdown⟩ := exists_y_monotone_split hh hV
  let U : ℕ → Point2D := fun k => edgeDir V (rotIdx h s k)
  have hUh : U h = U 0 := by simp [U, rotIdx_h_eq_zero]
  have hUl1 : ∀ k, l1 (U k) = 1 := fun k => l1_edgeDir hh hV _
  have hcross_pos : ∀ k, 0 < cross (U k) (U (k + 1)) := fun k => by
    have : U (k + 1) = edgeDir V (rotIdx h s k + 1) := by simp [U, rotIdx_succ hh]
    rw [this]
    exact dirDet_pos hh hV (rotIdx h s k)
  have hU_up : ∀ k, k < M → 0 ≤ (U k).y := fun k hk => by
    have hℓ := inv_pos.mpr (edgeL1_pos hh hV (rotIdx h s k))
    have hvec : edgeVec V (rotIdx h s k) = rotSeq V s (k + 1) - rotSeq V s k := by
      rw [edgeVec, rotSeq_eq_rotIdx, rotSeq_eq_rotIdx, rotIdx_succ hh]
    simp only [U, edgeDir, y_smul, hvec]
    exact mul_nonneg hℓ.le (hup k hk)
  have hU_down : ∀ k, M ≤ k → k < h → (U k).y ≤ 0 := fun k hk hkh => by
    have hℓ := inv_pos.mpr (edgeL1_pos hh hV (rotIdx h s k))
    have hvec : edgeVec V (rotIdx h s k) = rotSeq V s (k + 1) - rotSeq V s k := by
      rw [edgeVec, rotSeq_eq_rotIdx, rotSeq_eq_rotIdx, rotIdx_succ hh]
    simp only [U, edgeDir, y_smul, hvec]
    exact mul_nonpos_of_nonneg_of_nonpos hℓ.le (hdown k hk hkh)
  have hsum_eq : ∑ i : Fin h, dirDet V i =
      ∑ k ∈ Finset.range h, cross (U k) (U (k + 1)) := by
    have hshift : ∑ i : Fin h, dirDet V (i + s) = ∑ i : Fin h, dirDet V i :=
      Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
    have hpoint : ∀ i : Fin h, dirDet V (i + s) = cross (U i.val) (U (i.val + 1)) := fun i => by
      have hidx0 : i + s = rotIdx h s i.val := (rotIdx_fin_eq s i).symm
      unfold dirDet
      simp only [U]
      rw [hidx0, rotIdx_succ hh]
    rw [← hshift]
    simp_rw [hpoint]
    exact Fin.sum_univ_eq_sum_range (fun k => cross (U k) (U (k + 1))) h
  rw [hsum_eq]
  rw [← Finset.sum_range_add_sum_Ico (fun k => cross (U k) (U (k + 1))) hMh.le]
  have hsum1 : ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) ≤
      (U 0).x - (U (M - 1)).x := by
    calc ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1))
        ≤ ∑ k ∈ Finset.range (M - 1), ((U k).x - (U (k + 1)).x) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k < M - 1 := Finset.mem_range.mp hk
          exact cross_le_sub_x_of_upper (hUl1 k) (hUl1 (k + 1))
            (hU_up k (by omega)) (hU_up (k + 1) (by omega)) (hcross_pos k)
      _ = (U 0).x - (U (M - 1)).x := Finset.sum_range_sub' (fun k => (U k).x) (M - 1)
  have hfirst : ∑ k ∈ Finset.range M, cross (U k) (U (k + 1)) =
      ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) + cross (U (M - 1)) (U M) := by
    calc ∑ k ∈ Finset.range M, cross (U k) (U (k + 1))
        = ∑ k ∈ Finset.range ((M - 1) + 1), cross (U k) (U (k + 1)) := by
            congr 1; congr 1; omega
      _ = ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) +
            cross (U (M - 1)) (U ((M - 1) + 1)) := Finset.sum_range_succ _ _
      _ = ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) + cross (U (M - 1)) (U M) := by
            rw [Nat.sub_add_cancel hM1]
  have hmid : cross (U (M - 1)) (U M) ≤ (U (M - 1)).x + (U M).x + 2 :=
    cross_le_add_x_add_two_of_upper_lower (hUl1 (M - 1)) (hUl1 M)
      (hU_up (M - 1) (by omega)) (hU_down M le_rfl hMh)
  have hsecond : ∑ k ∈ Finset.Ico M h, cross (U k) (U (k + 1)) =
      ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) + cross (U (h - 1)) (U h) := by
    calc ∑ k ∈ Finset.Ico M h, cross (U k) (U (k + 1))
        = ∑ k ∈ Finset.Ico M ((h - 1) + 1), cross (U k) (U (k + 1)) := by
            congr 1; congr 1; omega
      _ = ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) +
            cross (U (h - 1)) (U (h - 1 + 1)) :=
            Finset.sum_Ico_succ_top (by omega : M ≤ h - 1) (fun k => cross (U k) (U (k + 1)))
      _ = ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) + cross (U (h - 1)) (U h) := by
            rw [show h - 1 + 1 = h by omega]
  have hsum2 : ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) ≤
      (U (h - 1)).x - (U M).x := by
    calc ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1))
        ≤ ∑ k ∈ Finset.Ico M (h - 1), ((U (k + 1)).x - (U k).x) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hkM, hkh1⟩ := Finset.mem_Ico.mp hk
          exact cross_le_sub_x_of_lower (hUl1 k) (hUl1 (k + 1))
            (hU_down k hkM (by omega)) (hU_down (k + 1) (by omega) (by omega)) (hcross_pos k)
      _ = ∑ k ∈ Finset.range (h - 1 - M), ((U (M + k + 1)).x - (U (M + k)).x) := by
          rw [Finset.sum_Ico_eq_sum_range]
      _ = (U (h - 1)).x - (U M).x := by
          have hsub := Finset.sum_range_sub (fun k => (U (M + k)).x) (h - 1 - M)
          rw [show M + (h - 1 - M) = h - 1 by omega] at hsub
          simpa only [add_assoc, add_zero] using hsub
  have hlast : cross (U (h - 1)) (U h) ≤ 2 - (U (h - 1)).x - (U 0).x := by
    have := cross_le_two_sub_add_x_of_lower_upper (hUl1 (h - 1)) (hUl1 0)
      (hU_down (h - 1) (by omega) (by omega)) (hU_up 0 hM1)
    simpa [hUh] using this
  linarith

/-! ## Step 1C: Three-variable AM-GM and `32 / h³` cubic ear theorem -/

theorem mul_three_le_cube_div_27 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h : (a + b + c) ^ 3 - 27 * (a * b * c) =
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) +
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- **A cubic small ear (`32 / h³`).** A strictly convex `h`-gon (`h ≥ 3`) inside
the unit square `[0, 1]²` has three consecutive vertices spanning a triangle of
area at most `32 / h³`. -/
theorem exists_small_ear_cubic {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V)
    (hsq : ∀ i, 0 ≤ (V i).x ∧ (V i).x ≤ 1 ∧ 0 ≤ (V i).y ∧ (V i).y ≤ 1) :
    ∃ i : Fin h, |orient (V i) (V (i + 1)) (V (i + 1 + 1))| / 2 ≤ 32 / (h : ℝ) ^ 3 := by
  set ℓ : Fin h → ℝ := fun i => edgeL1 V i
  set q : Fin h → ℝ := fun i => dirDet V i
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hperim : ∑ i, ℓ i ≤ 4 := by
    have hp := l1_perimeter_le hh hV (x₀ := 0) (y₀ := 0) (w := 1) (h := 1) (fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hsq i
      exact ⟨h1, by linarith, h3, by linarith⟩)
    change ∑ i, l1 (V (i + 1) - V i) ≤ 4
    linarith
  have hperim1 : ∑ i, ℓ (i + 1) ≤ 4 := by
    have : ∑ i, ℓ (i + 1) = ∑ i, ℓ i :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    rw [this]; exact hperim
  have hdet : ∑ i, q i ≤ 4 := sum_dirDet_le_four hh hV
  have hsum : ∑ i, (ℓ i + ℓ (i + 1) + q i) ≤ 12 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin h)), ℓ i + ℓ (i + 1) + q i ≤ 12 / (h : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ _i : Fin h, (12 / (h : ℝ)) < ∑ i, (ℓ i + ℓ (i + 1) + q i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcon i (Finset.mem_univ _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    field_simp at hlt
    linarith
  refine ⟨i, ?_⟩
  have hℓ0 : 0 ≤ ℓ i := (edgeL1_pos hh hV i).le
  have hℓ1 : 0 ≤ ℓ (i + 1) := (edgeL1_pos hh hV (i + 1)).le
  have hq0 : 0 ≤ q i := (dirDet_pos hh hV i).le
  have hamgm : 27 * (ℓ i * ℓ (i + 1) * q i) ≤ (ℓ i + ℓ (i + 1) + q i) ^ 3 :=
    mul_three_le_cube_div_27 hℓ0 hℓ1 hq0
  have hcube : (ℓ i + ℓ (i + 1) + q i) ^ 3 ≤ (12 / (h : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hi 3
  have horpos : 0 < orient (V i) (V (i + 1)) (V (i + 1 + 1)) := orient_consecutive_pos hh hV i
  have horeq : orient (V i) (V (i + 1)) (V (i + 1 + 1)) = ℓ i * ℓ (i + 1) * q i :=
    orient_consecutive_eq hh hV i
  rw [abs_of_pos horpos, horeq]
  have hprod : ℓ i * ℓ (i + 1) * q i ≤ 64 / (h : ℝ) ^ 3 := by
    calc ℓ i * ℓ (i + 1) * q i
        ≤ (ℓ i + ℓ (i + 1) + q i) ^ 3 / 27 := by linarith
      _ ≤ (12 / (h : ℝ)) ^ 3 / 27 := div_le_div_of_nonneg_right hcube (by norm_num)
      _ = 64 / (h : ℝ) ^ 3 := by field_simp; ring
  calc ℓ i * ℓ (i + 1) * q i / 2
      ≤ (64 / (h : ℝ) ^ 3) / 2 := div_le_div_of_nonneg_right hprod (by norm_num)
    _ = 32 / (h : ℝ) ^ 3 := by ring

/-- **A cubic small ear of a convex chain in the unit square**: area at most
`32 / h³`. -/
theorem exists_small_triangle_of_convexChain_cubic {h : ℕ} (hh : 3 ≤ h) {x : Fin h → Point2D}
    (hc : ConvexChain x)
    (hsq : ∀ i, 0 ≤ (x i).x ∧ (x i).x ≤ 1 ∧ 0 ≤ (x i).y ∧ (x i).y ≤ 1) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ 32 / (h : ℝ) ^ 3 := by
  have : NeZero h := ⟨by omega⟩
  obtain ⟨σ, hσ, hconv⟩ := hc.exists_seq hh
  obtain ⟨i, hi⟩ := exists_small_ear_cubic hh hconv fun i => hsq (σ i)
  obtain ⟨d1, d2, d3⟩ := fin_three_consecutive hh i
  exact ⟨σ i, σ (i + 1), σ (i + 1 + 1), hσ.ne d1, hσ.ne d3, hσ.ne d2, hi⟩

end ComputationalGeometry

/-! ## Step 1D: Heilbronn hull connection and 27 finite bounds (`N = 9..35`) -/

namespace ComputationalGeometry.Heilbronn

open MeasureTheory Set Point2D Finset

/-- A convex chain in `K ⊆ unitSquare` has a triangle of area at most `32 / h³`. -/
theorem le_of_convexChain_cubic {K : Set Point2D} (hKsq : K ⊆ unitSquare) {h : ℕ} (hh : 3 ≤ h)
    {b : ℝ} {x : Fin h → Point2D} (hsp : IsSpread K b x) (hc : ConvexChain x) :
    b ≤ 32 / (h : ℝ) ^ 3 := by
  obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := exists_small_triangle_of_convexChain_cubic hh hc
    (fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := hKsq (hsp.1 i)
      exact ⟨h1, by simpa [Point2D.x] using h2, h3, by simpa [Point2D.y] using h4⟩)
  calc b ≤ heilbronnArea (x i) (x j) (x k) := hsp.2 i j k hij hjk hik
    _ = |orient (x i) (x j) (x k)| / 2 := heilbronnArea_eq_orient _ _ _
    _ ≤ 32 / (h : ℝ) ^ 3 := hs

/-- **Both bounds in the unit square (cubic convex-hull bound).** -/
theorem square_le_hull_cubic {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D}
    (h : IsSpread unitSquare b x) :
    3 ≤ hullCount x ∧ hullCount x ≤ n ∧ b ≤ 1 / (2 * n - hullCount x - 2 : ℕ) ∧
      b ≤ 32 / (hullCount x : ℝ) ^ 3 := by
  have hx := noThreeCollinear_of_spread hb h
  have h3 := three_le_hullCount hn hx
  refine ⟨h3, hullCount_le' x, ?_, ?_⟩
  · have := le_of_hullCount convex_unitSquare (by rw [volume_unitSquare]; simp) hn hb h
    rwa [volume_unitSquare, ENNReal.toReal_one] at this
  · obtain ⟨σ, hσ, ⟨hc, _⟩⟩ := exists_hull_chain x hn hx
    exact le_of_convexChain_cubic subset_rfl h3 (h.comp hσ) hc

/-- The arithmetic step: `b ≤ 1/A` or `b ≤ c/h³`, with a finite check. -/
theorem le_of_check_cubic {b : ℝ} {A h p q c : ℕ} (hA : 0 < A) (hh : 0 < h) (hq : 0 < q)
    (h1 : b ≤ 1 / (A : ℝ)) (h2 : b ≤ c / (h : ℝ) ^ 3)
    (hc : q ≤ p * A ∨ c * q ≤ p * (h * h * h)) :
    b ≤ (p : ℝ) / q := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases hc with hc | hc
  · refine h1.trans ?_
    rw [div_le_div_iff₀ hA' hq']
    have : (q : ℝ) ≤ p * A := by exact_mod_cast hc
    linarith
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hq']
    have : (c : ℝ) * q ≤ p * (h * h * h) := by exact_mod_cast hc
    nlinarith [show (h : ℝ) ^ 3 = (h : ℝ) * (h * h) by ring]

/-- **`H(n) ≤ p/q` from a finite check over the hull vertex count (`32 / h³`).** -/
theorem square_upperBound_hull_cubic {n : ℕ} (hn : 3 ≤ n) {p q : ℕ} (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 32 * q ≤ p * (h * h * h)) :
    UpperBound unitSquare n ((p : ℝ) / q) := by
  intro b x hs
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  obtain ⟨h3, hle, h1, h2⟩ := square_le_hull_cubic hn hb hs
  exact le_of_check_cubic (by omega) (by omega) hq h1 h2
    (hcheck _ (Finset.mem_Icc.mpr ⟨h3, hle⟩))

/-- Mirror of `LeapsInBounds.radical` for Leaps in Bounds statement compatibility. -/
noncomputable def radical (terms : List (ℤ × ℕ)) (d : ℕ) : ℝ :=
  (terms.map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / d

/-- Mirror of `LeapsInBounds.Heilbronn.SquareRadicalUpperBound`. -/
def SquareRadicalUpperBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound unitSquare n (radical terms d)

theorem squareRadicalUpperBound_of_nat_div {n p q : ℕ}
    (h : UpperBound unitSquare n ((p : ℝ) / q)) :
    SquareRadicalUpperBound n [((p : ℤ), 1)] q := by
  simpa [SquareRadicalUpperBound, radical, Real.sqrt_one] using h

/-- **`SquareRadicalUpperBound n [(p, 1)] q` from the cubic hull-count check.** -/
theorem squareRadicalUpperBound_hull_cubic {n : ℕ} (hn : 3 ≤ n) {p q : ℕ} (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 32 * q ≤ p * (h * h * h)) :
    SquareRadicalUpperBound n [((p : ℤ), 1)] q :=
  squareRadicalUpperBound_of_nat_div (square_upperBound_hull_cubic hn hq hcheck)

/-! ### All 27 Heilbronn square upper bounds (`N = 9..35`) from PR #174 -/

theorem square_upper_cubic_9 : UpperBound unitSquare 9 ((1 : ℕ) / (10 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_9 : SquareRadicalUpperBound 9 [(1, 1)] 10 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_9

theorem square_upper_cubic_10 : UpperBound unitSquare 10 ((1 : ℕ) / (11 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_10 : SquareRadicalUpperBound 10 [(1, 1)] 11 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_10

theorem square_upper_cubic_11 : UpperBound unitSquare 11 ((1 : ℕ) / (13 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_11 : SquareRadicalUpperBound 11 [(1, 1)] 13 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_11

theorem square_upper_cubic_12 : UpperBound unitSquare 12 ((1 : ℕ) / (15 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_12 : SquareRadicalUpperBound 12 [(1, 1)] 15 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_12

theorem square_upper_cubic_13 : UpperBound unitSquare 13 ((1 : ℕ) / (16 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_13 : SquareRadicalUpperBound 13 [(1, 1)] 16 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_13

theorem square_upper_cubic_14 : UpperBound unitSquare 14 ((1 : ℕ) / (18 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_14 : SquareRadicalUpperBound 14 [(1, 1)] 18 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_14

theorem square_upper_cubic_15 : UpperBound unitSquare 15 ((1 : ℕ) / (20 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_15 : SquareRadicalUpperBound 15 [(1, 1)] 20 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_15

theorem square_upper_cubic_16 : UpperBound unitSquare 16 ((1 : ℕ) / (22 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_16 : SquareRadicalUpperBound 16 [(1, 1)] 22 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_16

theorem square_upper_cubic_17 : UpperBound unitSquare 17 ((1 : ℕ) / (23 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_17 : SquareRadicalUpperBound 17 [(1, 1)] 23 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_17

theorem square_upper_cubic_18 : UpperBound unitSquare 18 ((1 : ℕ) / (25 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_18 : SquareRadicalUpperBound 18 [(1, 1)] 25 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_18

theorem square_upper_cubic_19 : UpperBound unitSquare 19 ((1 : ℕ) / (27 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_19 : SquareRadicalUpperBound 19 [(1, 1)] 27 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_19

theorem square_upper_cubic_20 : UpperBound unitSquare 20 ((1 : ℕ) / (29 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_20 : SquareRadicalUpperBound 20 [(1, 1)] 29 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_20

theorem square_upper_cubic_21 : UpperBound unitSquare 21 ((1 : ℕ) / (31 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_21 : SquareRadicalUpperBound 21 [(1, 1)] 31 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_21

theorem square_upper_cubic_22 : UpperBound unitSquare 22 ((1 : ℕ) / (32 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_22 : SquareRadicalUpperBound 22 [(1, 1)] 32 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_22

theorem square_upper_cubic_23 : UpperBound unitSquare 23 ((1 : ℕ) / (34 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_23 : SquareRadicalUpperBound 23 [(1, 1)] 34 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_23

theorem square_upper_cubic_24 : UpperBound unitSquare 24 ((1 : ℕ) / (36 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_24 : SquareRadicalUpperBound 24 [(1, 1)] 36 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_24

theorem square_upper_cubic_25 : UpperBound unitSquare 25 ((1 : ℕ) / (38 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_25 : SquareRadicalUpperBound 25 [(1, 1)] 38 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_25

theorem square_upper_cubic_26 : UpperBound unitSquare 26 ((1 : ℕ) / (40 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_26 : SquareRadicalUpperBound 26 [(1, 1)] 40 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_26

theorem square_upper_cubic_27 : UpperBound unitSquare 27 ((32 : ℕ) / (1331 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_27 : SquareRadicalUpperBound 27 [(32, 1)] 1331 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_27

theorem square_upper_cubic_28 : UpperBound unitSquare 28 ((1 : ℕ) / (43 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_28 : SquareRadicalUpperBound 28 [(1, 1)] 43 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_28

theorem square_upper_cubic_29 : UpperBound unitSquare 29 ((1 : ℕ) / (45 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_29 : SquareRadicalUpperBound 29 [(1, 1)] 45 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_29

theorem square_upper_cubic_30 : UpperBound unitSquare 30 ((1 : ℕ) / (47 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_30 : SquareRadicalUpperBound 30 [(1, 1)] 47 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_30

theorem square_upper_cubic_31 : UpperBound unitSquare 31 ((1 : ℕ) / (49 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_31 : SquareRadicalUpperBound 31 [(1, 1)] 49 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_31

theorem square_upper_cubic_32 : UpperBound unitSquare 32 ((1 : ℕ) / (51 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_32 : SquareRadicalUpperBound 32 [(1, 1)] 51 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_32

theorem square_upper_cubic_33 : UpperBound unitSquare 33 ((1 : ℕ) / (53 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_33 : SquareRadicalUpperBound 33 [(1, 1)] 53 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_33

theorem square_upper_cubic_34 : UpperBound unitSquare 34 ((1 : ℕ) / (54 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_34 : SquareRadicalUpperBound 34 [(1, 1)] 54 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_34

theorem square_upper_cubic_35 : UpperBound unitSquare 35 ((1 : ℕ) / (56 : ℕ) : ℝ) :=
  square_upperBound_hull_cubic (by norm_num) (by norm_num) (by decide)
theorem square_radical_upper_cubic_35 : SquareRadicalUpperBound 35 [(1, 1)] 56 :=
  squareRadicalUpperBound_of_nat_div square_upper_cubic_35

end ComputationalGeometry.Heilbronn
