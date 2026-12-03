import LeanComputationalGeometry.Extremal.Packing.AngularOrder
import LeanComputationalGeometry.Extremal.Packing.CircleInCircleReduction

/-! # Angular lower bounds for circle-in-circle packing -/

namespace ComputationalGeometry

/-- The optimal minimum separation of `n` points in the unit disk is at most
the general angular pair-distance bound. -/
theorem unitDiskMaxSeparation_le_angularBound {n : ℕ} (hn : 2 ≤ n) :
    unitDiskMaxSeparation n hn ≤ max 1 (2 * Real.sin (Real.pi / (n : ℝ))) := by
  obtain ⟨x, hx, _hmax⟩ := maxSeparation_spec hn
    (isCompact_closedBall (0 : Point2D) 1)
    (by exact ⟨0, by simp [Metric.mem_closedBall]⟩)
  obtain ⟨i, j, hij, hdist⟩ := exists_pair_dist_le_of_ball (ρ := 1) hn (by norm_num) x (by
    intro k
    have hk := hx.1 k
    simpa [Metric.mem_closedBall, dist_zero_right] using hk)
  have hsep := hx.2 i j hij
  exact hsep.trans (by simpa using hdist)

/-- Every feasible packing of `n ≥ 2` unit circles in a radius-`R` disk
satisfies the angular lower bound on its container radius. -/
theorem angular_lower_bound_of_circleInCirclePacking {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ} {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    1 + 2 / max 1 (2 * Real.sin (Real.pi / (n : ℝ))) ≤ R := by
  let D := unitDiskMaxSeparation n hn
  let M := max 1 (2 * Real.sin (Real.pi / (n : ℝ)))
  have hD : 0 < D := unitDiskMaxSeparation_pos hn
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hDM : D ≤ M := unitDiskMaxSeparation_le_angularBound hn
  have hratio : 2 / M ≤ 2 / D := by
    apply (div_le_div_iff₀ hM hD).2
    nlinarith
  have hoptimal : 1 + 2 / D ≤ R := by
    simpa [D] using
      (exists_circleInCirclePacking_iff_unitDiskOptimalRadius hn).mp ⟨x, h⟩
  calc
    1 + 2 / M = 2 / M + 1 := by ring
    _ ≤ 2 / D + 1 := add_le_add_left hratio 1
    _ = 1 + 2 / D := by ring
    _ ≤ R := hoptimal

/-- A feasibility-form statement of the angular lower bound, valid for every
real container radius. -/
theorem exists_circleInCirclePacking_angular_lower_bound {n : ℕ}
    (hn : 2 ≤ n) {R : ℝ}
    (h : ∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) :
    1 + 2 / max 1 (2 * Real.sin (Real.pi / (n : ℝ))) ≤ R := by
  obtain ⟨x, hx⟩ := h
  exact angular_lower_bound_of_circleInCirclePacking hn hx

end ComputationalGeometry
