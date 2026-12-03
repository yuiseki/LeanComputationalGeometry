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

/-- For `2 ≤ n ≤ 6`, the angular scale in the max is the chord scale. -/
theorem one_le_two_sin_pi_div_n {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    1 ≤ 2 * Real.sin (Real.pi / (n : ℝ)) := by
  have hnR2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnR6 : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
  have hlow : Real.pi / 6 ≤ Real.pi / (n : ℝ) := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity : 0 < (n : ℝ))).2
    nlinarith [Real.pi_pos]
  have hupp : Real.pi / (n : ℝ) ≤ Real.pi / 2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ)) (by norm_num)).2
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by have := Real.pi_pos; nlinarith) hupp hlow
  rw [Real.sin_pi_div_six] at hsin
  nlinarith

/-- For `n ≥ 6`, the angular scale in the max is one. -/
theorem two_sin_pi_div_n_le_one {n : ℕ} (hn : 6 ≤ n) :
    2 * Real.sin (Real.pi / (n : ℝ)) ≤ 1 := by
  have hnR : 6 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlow : 0 ≤ Real.pi / (n : ℝ) := by positivity
  have hupp : Real.pi / (n : ℝ) ≤ Real.pi / 6 := by
    apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ)) (by norm_num)).2
    nlinarith [Real.pi_pos]
  have hpi6 : Real.pi / 6 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hlow' : -(Real.pi / 2) ≤ Real.pi / (n : ℝ) := by
    linarith [hlow, Real.pi_pos]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hlow' hpi6 hupp
  rw [Real.sin_pi_div_six] at hsin
  nlinarith

/-- The classical chord bound for `2 ≤ n ≤ 6`, stated directly for feasible
circle packings. -/
theorem circleInCircle_chord_lower_bound {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    {R : ℝ} {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    1 + 1 / Real.sin (Real.pi / (n : ℝ)) ≤ R := by
  have hgeneral := angular_lower_bound_of_circleInCirclePacking hn2 h
  rw [max_eq_right (one_le_two_sin_pi_div_n hn2 hn6)] at hgeneral
  have hsinpos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn2
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).2
      nlinarith [Real.pi_pos, hnR]
  have hidentity : 2 / (2 * Real.sin (Real.pi / (n : ℝ))) =
      1 / Real.sin (Real.pi / (n : ℝ)) := by
    field_simp
  rw [hidentity] at hgeneral
  exact hgeneral

/-- The classical radius-three lower bound for every `n ≥ 6`. -/
theorem circleInCircle_three_lower_bound {n : ℕ} (hn : 6 ≤ n)
    {R : ℝ} {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    3 ≤ R := by
  have hgeneral := angular_lower_bound_of_circleInCirclePacking (by omega) h
  rw [max_eq_left (two_sin_pi_div_n_le_one hn)] at hgeneral
  norm_num at hgeneral ⊢
  exact hgeneral

end ComputationalGeometry
