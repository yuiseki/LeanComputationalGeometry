import Mathlib.Geometry.Euclidean.Triangle

/-! # Radial distance formulas in real inner product spaces -/

namespace ComputationalGeometry

/-- A bilinear function on the unit square is bounded by its four corner
values. This is the algebraic step behind the unequal-radius estimate. -/
private theorem unit_square_bilinear_bound {u v c : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    u + v - 2 * c * u * v ≤ max 1 (2 - 2 * c) := by
  let w00 := (1 - u) * (1 - v)
  let w10 := u * (1 - v)
  let w01 := (1 - u) * v
  let w11 := u * v
  have h00 : 0 ≤ w00 := mul_nonneg (by linarith) (by linarith)
  have h10 : 0 ≤ w10 := mul_nonneg hu0 (by linarith)
  have h01 : 0 ≤ w01 := mul_nonneg (by linarith) hv0
  have h11 : 0 ≤ w11 := mul_nonneg hu0 hv0
  have hweights : w00 + w10 + w01 + w11 = 1 := by
    dsimp [w00, w10, w01, w11]
    ring
  have hrepr : u + v - 2 * c * u * v =
      w00 * 0 + w10 * 1 + w01 * 1 + w11 * (2 - 2 * c) := by
    dsimp [w00, w10, w01, w11]
    ring
  have h10M : 1 ≤ max 1 (2 - 2 * c) := le_max_left _ _
  have h11M : 2 - 2 * c ≤ max 1 (2 - 2 * c) := le_max_right _ _
  have hM0 : 0 ≤ max 1 (2 - 2 * c) := by linarith
  calc
    u + v - 2 * c * u * v = w00 * 0 + w10 * 1 + w01 * 1 + w11 * (2 - 2 * c) := hrepr
    _ ≤ w00 * max 1 (2 - 2 * c) + w10 * max 1 (2 - 2 * c) +
        w01 * max 1 (2 - 2 * c) + w11 * max 1 (2 - 2 * c) := by
      gcongr
    _ = max 1 (2 - 2 * c) := by rw [← add_mul, ← add_mul, ← add_mul, hweights, one_mul]

/-- Unequal-radius distance bound for two vectors in the same centered ball.
The maximum accounts for a configuration where one vector is at the origin. -/
theorem norm_sub_le_radial_angle_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    dist x y ≤ ρ * max 1 (2 * Real.sin (InnerProductGeometry.angle x y / 2)) := by
  by_cases hρ0 : ρ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hρ0] using hx) (norm_nonneg _))
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hρ0] using hy) (norm_nonneg _))
    simp [hx0, hy0, hρ0]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    let a := ‖x‖
    let b := ‖y‖
    let θ := InnerProductGeometry.angle x y
    let c := Real.cos θ
    let u := a / ρ
    let v := b / ρ
    let t := 2 * Real.sin (θ / 2)
    let m := max 1 t
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hau0 : 0 ≤ u := div_nonneg ha0 hρ
    have hav0 : 0 ≤ v := div_nonneg hb0 hρ
    have hau1 : u ≤ 1 := (div_le_one hρpos).2 hx
    have hav1 : v ≤ 1 := (div_le_one hρpos).2 hy
    have hpoly := unit_square_bilinear_bound (c := c) hau0 hau1 hav0 hav1
    have hscale : ρ ^ 2 * (u + v - 2 * c * u * v) =
        ρ * a + ρ * b - 2 * c * a * b := by
      dsimp [u, v]
      field_simp [ne_of_gt hρpos]
    have hcosHalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
      rw [show 2 * (θ / 2) / 2 = θ / 2 by ring]
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg x y
    have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi x y
    have ht0 : 0 ≤ t := by
      dsimp [t]
      apply mul_nonneg (by norm_num)
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith
    have htrig : 2 - 2 * c = t ^ 2 := by
      dsimp [c, t]
      nlinarith [hcosHalf]
    have hmaxsq : max 1 (t ^ 2) ≤ m ^ 2 := by
      dsimp [m]
      by_cases ht : 1 ≤ t
      · have htSq : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
        rw [max_eq_right ht, max_eq_right htSq]
      · have htlt : t < 1 := lt_of_not_ge ht
        have htSq : t ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 1 + t)]
        rw [max_eq_left htSq, max_eq_left htlt.le]
        norm_num
    have hcorner : max 1 (2 - 2 * c) ≤ m ^ 2 := by
      rw [htrig]
      exact hmaxsq
    have hdistSq : dist x y ^ 2 ≤ (ρ * m) ^ 2 := by
      have hformula : dist x y ^ 2 = a ^ 2 + b ^ 2 - 2 * c * a * b := by
        dsimp [a, b, c, θ]
        rw [dist_eq_norm]
        nlinarith [InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y]
      have harho : a ≤ ρ := hx
      have hbrho : b ≤ ρ := hy
      have haSq : a ^ 2 ≤ ρ * a := by
        nlinarith [mul_nonneg (sub_nonneg.mpr harho) ha0]
      have hbSq : b ^ 2 ≤ ρ * b := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hbrho) hb0]
      calc
        dist x y ^ 2 = a ^ 2 + b ^ 2 - 2 * c * a * b := hformula
        _ ≤ ρ * a + ρ * b - 2 * c * a * b := by nlinarith [haSq, hbSq]
        _ = ρ ^ 2 * (u + v - 2 * c * u * v) := hscale.symm
        _ ≤ ρ ^ 2 * max 1 (2 - 2 * c) :=
          mul_le_mul_of_nonneg_left hpoly (sq_nonneg ρ)
        _ ≤ ρ ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left hcorner (sq_nonneg ρ)
        _ = (ρ * m) ^ 2 := by ring
    apply (sq_le_sq₀ (dist_nonneg) (mul_nonneg hρ (le_trans (by norm_num) (le_max_left 1 t)))).1
    simpa [m, t, θ] using hdistSq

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
