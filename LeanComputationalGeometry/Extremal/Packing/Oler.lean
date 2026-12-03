import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Local inequality in the elementary proof of Oler's bound

Folkman and Graham reduce their finite packing inequality to local estimates
for triangles and quadrilaterals in a simplicial complex. This file records
the algebraic triangle estimate first; the Heron identity is an explicit
hypothesis so the geometric bridge can be added separately.
-/

namespace ComputationalGeometry

/-- **Triangle estimate from Heron's identity.** If `a ≥ b ≥ c ≥ 1` are the
side lengths of a triangle of area `A`, then
`4 A / √3 + a ≥ b + c`. The hypothesis `hHeron` makes the side-length/area
connection explicit; geometric triangles can discharge it using Heron's
identity. -/
theorem oler_triangle_inequality_of_heron {a b c A : ℝ}
    (hc : 1 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (htriangle : a ≤ b + c)
    (hA : 0 ≤ A)
    (hHeron : 16 * A ^ 2 = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c)) :
    4 / Real.sqrt 3 * A + a ≥ b + c := by
  let gap : ℝ := -a + b + c
  have hgap : 0 ≤ gap := by change 0 ≤ -a + b + c; linarith
  have hsecond : 1 ≤ a + b - c := by linarith
  have hthird : 1 ≤ a - b + c := by linarith
  have hsum : 0 ≤ a + b + c := by linarith
  have hfirst : 3 * gap ≤ a + b + c := by
    dsimp [gap]
    nlinarith [hba, hcb]
  have hproduct : 3 * gap ≤
      (a + b + c) * (a + b - c) * (a - b + c) := by
    calc
      3 * gap ≤ (a + b + c) * 1 * 1 := by nlinarith [hfirst]
      _ ≤ (a + b + c) * (a + b - c) * 1 := by
        gcongr
      _ ≤ (a + b + c) * (a + b - c) * (a - b + c) := by
        gcongr
  have hsqArea : 3 * gap ^ 2 ≤ 16 * A ^ 2 := by
    calc
      3 * gap ^ 2 ≤
          ((a + b + c) * (a + b - c) * (a - b + c)) * gap := by
        nlinarith [mul_le_mul_of_nonneg_right hproduct hgap]
      _ = 16 * A ^ 2 := by rw [hHeron]
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgapSq : gap ^ 2 ≤ 16 * A ^ 2 / 3 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (by nlinarith)
  have hscaledSq : 16 * A ^ 2 / 3 = (4 / Real.sqrt 3 * A) ^ 2 := by
    rw [mul_pow, div_pow, hsqrt]
    ring
  have hscaled : gap ≤ 4 / Real.sqrt 3 * A := by
    apply (sq_le_sq₀ hgap (mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) hA)).1
    rw [← hscaledSq]
    exact hgapSq
  dsimp [gap] at hscaled
  linarith

end ComputationalGeometry
