import LeanComputationalGeometry.Extremal.Packing.DiskGeometry

/-! # Exact integer-scaled certificates for rational disk packings -/

namespace ComputationalGeometry

/-- Rational center coordinates and a rational container radius represented
with one common positive denominator. -/
structure CirclePackingCertificate where
  n : ℕ
  declaredN : ℕ
  denominator : ℕ
  radiusNumerator : ℕ
  centers : Fin n → Int × Int
  deriving Repr

/-- The exact integer inequalities checked by a circle-packing certificate. -/
def CirclePackingCertificate.Valid (c : CirclePackingCertificate) : Prop :=
  c.declaredN = c.n ∧
  0 < c.denominator ∧
  c.denominator ≤ c.radiusNumerator ∧
  (∀ i, (c.centers i).1 ^ 2 + (c.centers i).2 ^ 2 ≤
    ((c.radiusNumerator : Int) - c.denominator) ^ 2) ∧
  ∀ i j, i ≠ j →
    ((c.centers i).1 - (c.centers j).1) ^ 2 +
      ((c.centers i).2 - (c.centers j).2) ^ 2 ≥ 4 * (c.denominator : Int) ^ 2

/-- Executable checker for exact integer-scaled rational certificates. -/
def checkCirclePacking (c : CirclePackingCertificate) : Bool :=
  decide (c.declaredN = c.n) && decide (0 < c.denominator) &&
    decide (c.denominator ≤ c.radiusNumerator) &&
    decide (∀ i : Fin c.n, (c.centers i).1 ^ 2 + (c.centers i).2 ^ 2 ≤
      ((c.radiusNumerator : Int) - c.denominator) ^ 2) &&
    decide (∀ i j : Fin c.n, i ≠ j →
      ((c.centers i).1 - (c.centers j).1) ^ 2 +
        ((c.centers i).2 - (c.centers j).2) ^ 2 ≥ 4 * (c.denominator : Int) ^ 2)

/-- Soundness: a passing checker certificate gives a real circle packing at
the exact rational radius. -/
theorem checkCirclePacking_sound (c : CirclePackingCertificate)
    (h : checkCirclePacking c = true) :
    ∃ x : Fin c.n → Point2D,
      IsCircleInCirclePacking ((c.radiusNumerator : ℝ) / c.denominator) x := by
  have hv : c.Valid := by
    simp only [CirclePackingCertificate.Valid]
    simp [checkCirclePacking, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hN, hden⟩, hR⟩, hcoord⟩, hpair⟩
    exact ⟨hN, hden, hR, hcoord, hpair⟩
  let d : ℝ := c.denominator
  let R : ℝ := c.radiusNumerator / d
  let x : Fin c.n → Point2D := fun i =>
    Point2D.mk ((c.centers i).1 / d) ((c.centers i).2 / d)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hv.2.1
  have hR : 1 ≤ R := by
    dsimp [R, d]
    apply (le_div_iff₀ (by exact_mod_cast hv.2.1 : 0 < (c.denominator : ℝ))).2
    norm_num at hv ⊢
    exact_mod_cast hv.2.2.1
  refine ⟨x, ?_⟩
  constructor
  · intro i
    have hcoordInt := hv.2.2.2.1 i
    have hcoord : ((c.centers i).1 : ℝ) ^ 2 + ((c.centers i).2 : ℝ) ^ 2 ≤
        ((c.radiusNumerator : ℝ) - d) ^ 2 := by
      have hcast : (((c.radiusNumerator : Int) - c.denominator : Int) : ℝ) =
          (c.radiusNumerator : ℝ) - d := by simp [d, Int.cast_sub]
      rw [← hcast]
      exact_mod_cast hcoordInt
    have hscaled : ((c.centers i).1 : ℝ) ^ 2 / d ^ 2 +
        ((c.centers i).2 : ℝ) ^ 2 / d ^ 2 ≤
        ((c.radiusNumerator : ℝ) - d) ^ 2 / d ^ 2 := by
      rw [← add_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hd)]
      exact hcoord
    have hnorm : ‖x i‖ ^ 2 =
        ((c.centers i).1 : ℝ) ^ 2 / d ^ 2 + ((c.centers i).2 : ℝ) ^ 2 / d ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [x, Point2D.mk, d, div_pow]
    have hclear : 0 ≤ R - 1 := by linarith
    have hclearSq : (R - 1) ^ 2 = ((c.radiusNumerator : ℝ) - d) ^ 2 / d ^ 2 := by
      have hnum : R - 1 = ((c.radiusNumerator : ℝ) - d) / d := by
        dsimp [R]
        field_simp [ne_of_gt hd]
      rw [hnum, div_pow]
    rw [← hnorm, ← hclearSq] at hscaled
    exact (sq_le_sq₀ (norm_nonneg _) hclear).1 hscaled
  · intro i j hij
    have hpairInt := hv.2.2.2.2 i j hij
    have hpair : 4 * d ^ 2 ≤
        (((c.centers i).1 - (c.centers j).1 : Int) : ℝ) ^ 2 +
          (((c.centers i).2 - (c.centers j).2 : Int) : ℝ) ^ 2 := by
      have hcast : ((c.denominator : Int) : ℝ) = d := by simp [d]
      rw [← hcast]
      exact_mod_cast hpairInt
    have hscaled : 4 ≤
        (((c.centers i).1 : ℝ) - (c.centers j).1) ^ 2 / d ^ 2 +
        (((c.centers i).2 : ℝ) - (c.centers j).2) ^ 2 / d ^ 2 := by
      rw [← add_div]
      have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hd)).2 hpair
      simpa [hd.ne'] using hdiv
    have hdist : dist (x i) (x j) ^ 2 =
        (((c.centers i).1 : ℝ) - (c.centers j).1) ^ 2 / d ^ 2 +
        (((c.centers i).2 : ℝ) - (c.centers j).2) ^ 2 / d ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      simp [x, Point2D.mk, d, div_sub_div_same, div_pow]
    rw [← hdist] at hscaled
    exact (sq_le_sq₀ (by norm_num) dist_nonneg).1 (by norm_num at hscaled ⊢; exact hscaled)

end ComputationalGeometry
