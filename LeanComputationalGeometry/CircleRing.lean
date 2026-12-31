import LeanComputationalGeometry.OverlayRings
import LeanComputationalGeometry.Polygon.SignedArea

/-!
# The area of a circle drawn with `n` points

Programs draw a circle as a ring of `n` points on it. How much area is lost?

* `signedArea_circleRing`: the area is `n / 2 · r² · sin (2 π / n)`.
* `signedArea_circleRing_lt`: **it is always less than `π r²`**.
* `signedArea_circleRing_strictMono`: **more points give more area**, so of two circles of the same radius the
  one drawn with fewer points is smaller.
* `circle_area_sub_le`: what is missing is at most `2 π³ r² / (3 n²)`.
* `tendsto_signedArea_circleRing`: it tends to `π r²`.

This is in the plane. On the sphere, and for the area formulas used there, it is not proved.
-/

namespace ComputationalGeometry

open Real Filter Topology
open Point2D (x_mk y_mk)

/-- `n` points on the circle of radius `r` around the origin, evenly spaced and counterclockwise. -/
noncomputable def circleRing (r : ℝ) (n : ℕ) : RawPolygon := ⟨n, fun k => polar r (2 * π * k / n)⟩

theorem cross_polar (r s t : ℝ) : cross (polar r s) (polar r t) = r ^ 2 * sin (t - s) := by
  simp only [cross, polar, x_mk, y_mk, sin_sub]; ring

theorem circleRing_next (r : ℝ) {n : ℕ} (k : Fin n) :
    (circleRing r n).vertex ((circleRing r n).next k) = polar r (2 * π * k / n + 2 * π / n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  change polar r (2 * π * ((finRotate n k : Fin n) : ℕ) / n) = _
  rw [val_finRotate]
  rcases Nat.lt_or_ge ((k : ℕ) + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]; congr 1; push_cast; ring
  · have hk : (k : ℕ) + 1 = n := le_antisymm k.isLt h
    have hk' : (k : ℝ) + 1 = n := by exact_mod_cast hk
    rw [hk, Nat.mod_self, show 2 * π * (k : ℝ) / n + 2 * π / n = 2 * π * ((0 : ℕ) : ℝ) / n + 2 * π by
      field_simp; rw [Nat.cast_zero, zero_add, hk'], polar_add_two_pi]

/-- **The area of the ring.** -/
theorem signedArea_circleRing (r : ℝ) (n : ℕ) :
    (circleRing r n).signedArea = n / 2 * r ^ 2 * sin (2 * π / n) := by
  have h : (circleRing r n).signedArea2 = ∑ _k : Fin n, r ^ 2 * sin (2 * π / n) :=
    Finset.sum_congr rfl fun (k : Fin n) _ => by
      have e := circleRing_next r k
      exact (congrArg (cross (polar r (2 * π * k / n))) e).trans
        ((cross_polar r _ _).trans (by rw [add_sub_cancel_left]))
  rw [RawPolygon.signedArea, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **It is less than the area of the disk.** -/
theorem signedArea_circleRing_lt {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (circleRing r n).signedArea < π * r ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [signedArea_circleRing]
  calc n / 2 * r ^ 2 * sin (2 * π / n) < n / 2 * r ^ 2 * (2 * π / n) :=
        mul_lt_mul_of_pos_left (sin_lt (by positivity)) (by positivity)
    _ = π * r ^ 2 := by field_simp

/-- **More points give more area.** -/
theorem signedArea_circleRing_strictMono {r : ℝ} (hr : 0 < r) {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (circleRing r m).signedArea < (circleRing r n).signedArea := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < 2 * π / m := by positivity
  have hxπ : 2 * π / m ≤ π := by
    rw [div_le_iff₀ hm0]; nlinarith [pi_pos]
  have h := strictConcaveOn_sin_Icc.2 (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 π)
    (⟨hx.le, hxπ⟩ : 2 * π / m ∈ Set.Icc 0 π) hx.ne (show (0 : ℝ) < 1 - m / n by rw [sub_pos, div_lt_one hn0]; exact hmn')
    (show (0 : ℝ) < m / n by positivity) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at h
  rw [show (m : ℝ) / n * (2 * π / m) = 2 * π / n by field_simp] at h
  have h2 : m * sin (2 * π / m) < n * sin (2 * π / n) := by
    have := mul_lt_mul_of_pos_left h hn0
    rwa [← mul_assoc, mul_div_cancel₀ _ hn0.ne'] at this
  rw [signedArea_circleRing, signedArea_circleRing]
  nlinarith [mul_lt_mul_of_pos_left h2 (by positivity : 0 < r ^ 2 / 2)]

/-- **What is missing falls with the square of the number of points.** -/
theorem circle_area_sub_le (r : ℝ) {n : ℕ} (hn : 0 < n) :
    π * r ^ 2 - (circleRing r n).signedArea ≤ 2 / 3 * π ^ 3 * r ^ 2 / n ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := (sin_gt_sub_cube (by positivity : 0 < 2 * π / n)).le
  rw [signedArea_circleRing]
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n / 2 * r ^ 2)
  have e : n / 2 * r ^ 2 * (2 * π / n - (2 * π / n) ^ 3 / 6) =
      π * r ^ 2 - 2 / 3 * π ^ 3 * r ^ 2 / n ^ 2 := by
    field_simp; ring
  linarith

/-- With more and more points the area tends to that of the disk. -/
theorem tendsto_signedArea_circleRing {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (circleRing r n).signedArea) atTop (𝓝 (π * r ^ 2)) := by
  have h : Tendsto (fun n : ℕ => π * r ^ 2 - 2 / 3 * π ^ 3 * r ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 (π * r ^ 2)) := by
    have := (tendsto_const_nhds (x := 2 / 3 * π ^ 3 * r ^ 2)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [circle_area_sub_le r hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn using (signedArea_circleRing_lt hr hn).le

end ComputationalGeometry
