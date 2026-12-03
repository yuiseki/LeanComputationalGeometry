import LeanComputationalGeometry.Extremal.Packing.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! # Euclidean disk geometry for finite packings -/

namespace ComputationalGeometry

/-- In a real normed space with a unit direction, a closed ball is contained
in the origin-centered closed ball exactly when center norm plus radius fits. -/
theorem closedBall_subset_originClosedBall_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hunit : ∃ e : E, ‖e‖ = 1) {x : E} {r R : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r ⊆ Metric.closedBall (0 : E) R ↔ ‖x‖ + r ≤ R := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := hunit
    by_cases hx : x = 0
    · have hy : r • e ∈ Metric.closedBall x r := by
        simp [hx, Metric.mem_closedBall, dist_zero_right, norm_smul, he,
          Real.norm_eq_abs, abs_of_nonneg hr]
      have houter := h hy
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he,
        Real.norm_eq_abs, abs_of_nonneg hr] at houter
      simpa [hx] using houter
    · have hq : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := (1 + r / ‖x‖) • x
      have hyx : y - x = (r / ‖x‖) • x := by
        dsimp [y]
        module
      have hdist : dist x y = r := by
        rw [dist_comm, dist_eq_norm, hyx, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr hq.le)]
        field_simp [ne_of_gt hq]
      have hnorm : ‖y‖ = ‖x‖ + r := by
        dsimp [y]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ 1 + r / ‖x‖)]
        field_simp [ne_of_gt hq]
      have hy : y ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall, dist_comm, hdist]
      have houter := h hy
      rw [Metric.mem_closedBall, dist_zero_right, hnorm] at houter
      exact houter
  · intro h z hz
    rw [Metric.mem_closedBall] at hz ⊢
    calc
      dist z 0 = ‖z‖ := by rw [dist_zero_right]
      _ = ‖(z - x) + x‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ = dist z x + ‖x‖ := by rw [dist_eq_norm]
      _ ≤ r + ‖x‖ := add_le_add_left hz ‖x‖
      _ ≤ R := by linarith

/-- The same closed-ball containment criterion needs only nontriviality of the
real normed space; a unit direction is obtained by normalizing a nonzero vector. -/
theorem closedBall_subset_originClosedBall_iff_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x : E} {r R : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r ⊆ Metric.closedBall (0 : E) R ↔ ‖x‖ + r ≤ R := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hunit : ‖‖e‖⁻¹ • e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hepos)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)
  exact closedBall_subset_originClosedBall_iff ⟨‖e‖⁻¹ • e, hunit⟩ hr

/-- Center-coordinate form of packing unit balls inside a disk centered at zero. -/
def IsCircleInCirclePacking {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (R : ℝ) (x : Fin n → E) : Prop :=
  (∀ i, ‖x i‖ ≤ R - 1) ∧ ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)

/-- Unit-ball packing in an origin-centered disk is exactly the usual center norm and
pairwise-distance constraint. This equivalence includes `n = 0`, where both conditions
are vacuous and no lower bound on the container radius is implied. -/
theorem isBallPacking_iff_isCircleInCirclePacking
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {n : ℕ} {R : ℝ} {x : Fin n → E} :
    IsBallPacking (Metric.closedBall (0 : E) R) 1 x ↔ IsCircleInCirclePacking R x := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := (closedBall_subset_originClosedBall_iff_of_nontrivial
        (E := E) (x := x i) (r := 1) (R := R) (by norm_num)).1 (h.2.1 i)
      linarith
    · intro i j hij
      have hdisj := h.2.2 i j hij
      have hdist := (disjoint_ball_ball_iff (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1)).1 hdisj
      linarith
  · rintro ⟨hcenter, hpair⟩
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i z hz
      apply (closedBall_subset_originClosedBall_iff_of_nontrivial
        (E := E) (x := x i) (r := 1) (R := R) (by norm_num)).2
      linarith [hcenter i]
      exact (Metric.mem_closedBall.mp hz)
    · intro i j hij
      apply (disjoint_ball_ball_iff (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1)).2
      linarith [hpair i j hij]

/-- A nonempty unit-ball packing in the disk forces its radius to be at least one. -/
theorem one_le_radius_of_isCircleInCirclePacking
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hn : 1 ≤ n) {R : ℝ} {x : Fin n → E}
    (h : IsCircleInCirclePacking R x) : 1 ≤ R := by
  have hcenter := h.1 ⟨0, by omega⟩
  have : 0 ≤ ‖x ⟨0, by omega⟩‖ := norm_nonneg _
  linarith

end ComputationalGeometry
