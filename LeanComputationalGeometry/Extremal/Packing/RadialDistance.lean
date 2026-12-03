import Mathlib.Geometry.Euclidean.Triangle

/-! # Radial distance formulas in real inner product spaces -/

namespace ComputationalGeometry

/-- The chord length between equal-radius vectors is determined by their
unoriented angle. -/
theorem dist_eq_two_mul_radius_sin_half_angle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hxy : ‖x‖ = ‖y‖) :
    dist x y = 2 * ‖x‖ * Real.sin (InnerProductGeometry.angle x y / 2) := by
  let θ := InnerProductGeometry.angle x y
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg x y
  have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi x y
  have hsin : 0 ≤ Real.sin (θ / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith
    · linarith
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    rw [show 2 * (θ / 2) / 2 = θ / 2 by ring]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsq := InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  rw [hxy] at hsq
  have hsq' : dist x y ^ 2 = (2 * ‖x‖ * Real.sin (θ / 2)) ^ 2 := by
    rw [dist_eq_norm]
    dsimp [θ] at hcos hsq
    rw [hxy]
    linear_combination hsq + 2 * ‖y‖ ^ 2 * hcos
  apply (sq_eq_sq₀ (dist_nonneg) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hsin)).1
  simpa [θ] using hsq'

end ComputationalGeometry
