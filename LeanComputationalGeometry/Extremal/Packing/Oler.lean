import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Triangle
import LeanComputationalGeometry.Distance
import LeanComputationalGeometry.Orientation

/-! # Local inequality in the elementary proof of Oler's bound

Folkman and Graham reduce their finite packing inequality to local estimates
for triangles and quadrilaterals in a simplicial complex. This file records
the algebraic triangle estimate first; the Heron identity is an explicit
hypothesis so the geometric bridge can be added separately.
-/

namespace ComputationalGeometry

open scoped Real
open EuclideanGeometry

/-- **Signed-area compatibility of the two diagonal splits of a quadrilateral.**
The sum of the two oriented triangle double areas does not depend on which
diagonal is used. -/
theorem orient_sum_eq_of_quadrilateral_diagonal {a b c d : Point2D} :
    orient a b c + orient a c d = orient a b d + orient b c d := by
  simp only [orient_def]
  ring

/-- The absolute planar cross product is the sine of the angle times the two
vector lengths. This identifies the sine-area expression used in the local
Oler estimates with the absolute oriented double area. -/
theorem abs_cross_eq_sin_angle_mul_norms (u v : Point2D) :
    |cross u v| = Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) := by
  have hdet : dot u u * dot v v - dot u v * dot u v = cross u v ^ 2 := by
    simp only [dot, cross, Point2D.x, Point2D.y]
    ring
  have hsine := InnerProductGeometry.sin_angle_mul_norm_mul_norm u v
  rw [inner_eq_dot, inner_eq_dot, inner_eq_dot, hdet, Real.sqrt_sq_eq_abs] at hsine
  exact hsine.symm

/-- The absolute signed double area of a triangle is the product of its two
side lengths and the sine of their included angle. -/
theorem abs_orient_eq_dist_mul_sin_angle (a b c : Point2D) :
    |orient a b c| =
      Real.sin (∠ b a c) * (dist a b * dist a c) := by
  change |cross (b - a) (c - a)| =
    Real.sin (InnerProductGeometry.angle (b - a) (c - a)) * (dist a b * dist a c)
  rw [dist_eq_norm_vsub Point2D a b, dist_eq_norm_vsub Point2D a c]
  simp only [vsub_eq_sub]
  simpa only [norm_sub_rev] using abs_cross_eq_sin_angle_mul_norms (b - a) (c - a)

/-- Heron's identity for a Euclidean triangle, with its area represented by
half the absolute orientation determinant. -/
theorem heron_identity_of_orient (A B C : Point2D) :
    4 * orient A B C ^ 2 =
      (dist B C + dist A B + dist A C) *
        (dist B C + dist A B - dist A C) *
        (dist B C - dist A B + dist A C) *
        (-dist B C + dist A B + dist A C) := by
  let a := dist B C
  let b := dist A C
  let c := dist A B
  let θ := ∠ B A C
  have hcos := EuclideanGeometry.law_cos B A C
  have hcos' : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos θ := by
    dsimp [a, b, c, θ]
    rw [dist_comm B A, dist_comm C A] at hcos
    linear_combination hcos
  have harea := abs_orient_eq_dist_mul_sin_angle A B C
  have hareaSq : orient A B C ^ 2 = (b * c) ^ 2 * Real.sin θ ^ 2 := by
    dsimp [b, c, θ]
    rw [← sq_abs (orient A B C), harea]
    ring
  have htrig := Real.sin_sq_add_cos_sq θ
  have hquad : 4 * orient A B C ^ 2 =
      4 * (b * c) ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
    calc
      4 * orient A B C ^ 2 = 4 * (b * c) ^ 2 * Real.sin θ ^ 2 := by rw [hareaSq]; ring
      _ = 4 * (b * c) ^ 2 * (1 - Real.cos θ ^ 2) := by rw [← htrig]; ring
      _ = 4 * (b * c) ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by rw [hcos']; ring
  have hfactor :
      (a + c + b) * (a + c - b) * (a - c + b) * (-a + c + b) =
        4 * (b * c) ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by ring
  calc
    4 * orient A B C ^ 2 =
        4 * (b * c) ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := hquad
    _ = (a + c + b) * (a + c - b) * (a - c + b) * (-a + c + b) := hfactor.symm
    _ = _ := by simp [a, b, c]

/-- For a counterclockwise triangle, the sine-area formula equals its signed
double area. -/
theorem sine_area_eq_orient_of_nonneg {a b c : Point2D}
    (h : 0 ≤ orient a b c) :
    dist a b * dist b c * Real.sin (∠ a b c) = orient a b c := by
  have harea := abs_orient_eq_dist_mul_sin_angle b a c
  rw [orient_swap₁₂, abs_neg, abs_of_nonneg h] at harea
  simpa [dist_comm, mul_comm, mul_left_comm, mul_assoc] using harea.symm

/-- On a counterclockwise quadrilateral split along `A-C`, the sum of the two
sine-area expressions is its signed double area. -/
theorem oler_quadrilateral_sine_area_eq_orient_of_ccw
    {A B C D : Point2D}
    (hABC : 0 ≤ orient A B C) (hACD : 0 ≤ orient A C D) :
    dist A B * dist B C * Real.sin (∠ A B C) +
        dist A D * dist D C * Real.sin (∠ A D C) =
      orient A B C + orient A C D := by
  have h₁ := sine_area_eq_orient_of_nonneg hABC
  have h₂ := sine_area_eq_orient_of_nonneg (a := C) (b := D) (c := A)
    (by simpa [orient_rotate] using hACD)
  have h₂' : dist A D * dist D C * Real.sin (∠ A D C) = orient A C D := by
    simpa [orient_rotate, EuclideanGeometry.angle_comm, dist_comm,
      mul_comm, mul_left_comm, mul_assoc] using h₂
  linarith [h₁, h₂']

/-- The two triangulations of a counterclockwise quadrilateral have equal
total sine-area, once all four constituent triangle orientations are
nonnegative. -/
theorem oler_quadrilateral_sine_area_diagonal_eq
    {A B C D : Point2D}
    (hABC : 0 ≤ orient A B C) (hACD : 0 ≤ orient A C D)
    (hBCD : 0 ≤ orient B C D) (hBDA : 0 ≤ orient B D A) :
    dist A B * dist B C * Real.sin (∠ A B C) +
        dist A D * dist D C * Real.sin (∠ A D C) =
      dist B C * dist C D * Real.sin (∠ B C D) +
        dist B A * dist A D * Real.sin (∠ B A D) := by
  have hAC := oler_quadrilateral_sine_area_eq_orient_of_ccw hABC hACD
  have hBD := oler_quadrilateral_sine_area_eq_orient_of_ccw hBCD hBDA
    (A := B) (B := C) (C := D) (D := A)
  have hflip := orient_sum_eq_of_quadrilateral_diagonal (a := A) (b := B) (c := C) (d := D)
  have horient : orient A B C + orient A C D = orient B C D + orient B D A := by
    rw [orient_rotate A B D]
    linarith [hflip]
  calc
    _ = orient A B C + orient A C D := hAC
    _ = orient B C D + orient B D A := horient
    _ = _ := hBD.symm

/-- In a noncollinear Euclidean triangle, the angle opposite a longest side
is at least `π/3`. This packages Mathlib's side-angle order and triangle-angle
sum results for the Oler local estimates. -/
theorem pi_div_three_le_angle_of_longest_side
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {a b c : P} (hnc : ¬Collinear ℝ ({a, b, c} : Set P))
    (hab : dist a b ≤ dist a c) (hcb : dist c b ≤ dist a c) :
    Real.pi / 3 ≤ ∠ a b c := by
  apply EuclideanGeometry.pi_div_three_le_angle_of_le_of_le
  · simpa [EuclideanGeometry.angle_comm] using
      (EuclideanGeometry.angle_le_iff_dist_le hnc).2 hab
  · have hnc' : ¬Collinear ℝ ({c, b, a} : Set P) := by
      have hs : ({c, b, a} : Set P) = ({a, b, c} : Set P) := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hs]
      exact hnc
    have hside : dist c b ≤ dist c a := by simpa [dist_comm] using hcb
    simpa [EuclideanGeometry.angle_comm] using
      (EuclideanGeometry.angle_le_iff_dist_le hnc').2 hside

/-- The sine on the middle third of a half-turn is bounded below by the
equilateral-triangle value. This is the trigonometric ingredient in the
quadrilateral area estimate. -/
theorem sin_pi_div_three_le_of_mem_middle_third {θ : ℝ}
    (h₁ : Real.pi / 3 ≤ θ) (h₂ : θ ≤ 2 * Real.pi / 3) :
    Real.sqrt 3 / 2 ≤ Real.sin θ := by
  rw [← Real.sin_pi_div_three]
  by_cases hmid : θ ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      hmid h₁
  · rw [← Real.sin_pi_sub θ]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    linarith [Real.pi_pos, h₂]

/-- Two angles each at least `π/3` and with sum at most `π` both lie in the
middle third of a half-turn. Consequently either one's sine has the Oler
quadrilateral lower bound. -/
theorem sin_pi_div_three_le_of_two_angles {θ φ : ℝ}
    (hθ : Real.pi / 3 ≤ θ) (hφ : Real.pi / 3 ≤ φ)
    (hsum : θ + φ ≤ Real.pi) :
    Real.sqrt 3 / 2 ≤ Real.sin θ ∧ Real.sqrt 3 / 2 ≤ Real.sin φ := by
  have hθupper : θ ≤ 2 * Real.pi / 3 := by linarith
  have hφupper : φ ≤ 2 * Real.pi / 3 := by linarith
  exact ⟨sin_pi_div_three_le_of_mem_middle_third hθ hθupper,
    sin_pi_div_three_le_of_mem_middle_third hφ hφupper⟩

/-- **Select an opposite angle pair for a quadrilateral split into two
triangles.** If the two triangle angle sums are `π`, then either the angles at
the two vertices opposite the shared diagonal sum to at most `π`, or the sums
of the two split angles at each diagonal endpoint do. -/
theorem oler_choose_angle_pair_of_two_triangle_sums
    {a b c d e f : ℝ}
    (h₁ : a + b + c = Real.pi) (h₂ : d + e + f = Real.pi) :
    b + e ≤ Real.pi ∨ (a + d) + (c + f) ≤ Real.pi := by
  by_cases h : b + e ≤ Real.pi
  · exact Or.inl h
  · right
    linarith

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

/-- Oler's local triangle inequality for an actual Euclidean triangle. The
area is half the absolute orientation, and Heron's identity is discharged
from the point coordinates and Euclidean distance. -/
theorem oler_triangle_inequality_of_points
    {A B C : Point2D}
    (hC : 1 ≤ dist C A) (hCB : dist C A ≤ dist B C)
    (hBA : dist B C ≤ dist A B) :
    4 / Real.sqrt 3 * (|orient A B C| / 2) + dist A B ≥
      dist B C + dist C A := by
  let area : ℝ := |orient A B C| / 2
  have htriangle : dist A B ≤ dist B C + dist C A := by
    simpa [dist_comm] using (dist_triangle B C A)
  have harea : 0 ≤ area := by
    dsimp [area]
    positivity
  have hHeron : 16 * area ^ 2 =
      (dist A B + dist B C + dist C A) *
        (dist A B + dist B C - dist C A) *
        (dist A B - dist B C + dist C A) *
        (-dist A B + dist B C + dist C A) := by
    have hh := heron_identity_of_orient A B C
    calc
      16 * area ^ 2 = 4 * orient A B C ^ 2 := by
        dsimp [area]
        rw [div_pow, sq_abs]
        ring
      _ = (dist B C + dist A B + dist A C) *
            (dist B C + dist A B - dist A C) *
            (dist B C - dist A B + dist A C) *
            (-dist B C + dist A B + dist A C) := hh
      _ = (dist A B + dist B C + dist C A) *
            (dist A B + dist B C - dist C A) *
            (dist A B - dist B C + dist C A) *
            (-dist A B + dist B C + dist C A) := by
          rw [dist_comm C A]
          ring
  exact oler_triangle_inequality_of_heron hC hCB hBA htriangle harea hHeron

/-- **Quadrilateral estimate after the geometric area step.** For four sides
at least one, the lower bound `A ≥ √3 (s*t + u*v) / 4` implies the local
inequality used in the quadrilateral case of the elementary Oler proof.
Deriving this area lower bound from convexity, diagonal constraints, and angle
estimates is a separate geometric lemma. -/
theorem oler_quadrilateral_inequality_of_area_lower_bound
    {s t u v A : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hArea : s * t + u * v ≤ 4 / Real.sqrt 3 * A) :
    s + t + u + v ≤ 4 / Real.sqrt 3 * A + 2 := by
  calc
    s + t + u + v ≤ s * t + u * v + 2 := by
      have hst : 0 ≤ (s - 1) * (t - 1) :=
        mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
      have huv : 0 ≤ (u - 1) * (v - 1) :=
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
      nlinarith
    _ ≤ 4 / Real.sqrt 3 * A + 2 := by linarith

/-- **Oler's quadrilateral estimate from its angle data.** The area is written
as the sum of the two triangle areas along a diagonal. The geometric argument
that supplies the two angle lower bounds and their sum constraint is separate. -/
theorem oler_quadrilateral_inequality_of_angle_data
    {s t u v θ φ : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hθ : Real.pi / 3 ≤ θ) (hφ : Real.pi / 3 ≤ φ)
    (hsum : θ + φ ≤ Real.pi) :
    s + t + u + v ≤
      4 / Real.sqrt 3 * ((s * t * Real.sin θ + u * v * Real.sin φ) / 2) + 2 := by
  have hsin := sin_pi_div_three_le_of_two_angles hθ hφ hsum
  have hroot : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hroot_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hst : 0 ≤ s * t := mul_nonneg (by linarith) (by linarith)
  have huv : 0 ≤ u * v := mul_nonneg (by linarith) (by linarith)
  have hweighted : Real.sqrt 3 / 2 * (s * t + u * v) ≤
      s * t * Real.sin θ + u * v * Real.sin φ := by
    have hst' := mul_nonneg hst (sub_nonneg.mpr hsin.1)
    have huv' := mul_nonneg huv (sub_nonneg.mpr hsin.2)
    nlinarith
  have hArea : s * t + u * v ≤ 4 / Real.sqrt 3 *
      ((s * t * Real.sin θ + u * v * Real.sin φ) / 2) := by
    calc
      s * t + u * v =
          2 / Real.sqrt 3 * (Real.sqrt 3 / 2 * (s * t + u * v)) := by
        field_simp [ne_of_gt hroot]
      _ ≤ 2 / Real.sqrt 3 *
          (s * t * Real.sin θ + u * v * Real.sin φ) :=
        mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ = 4 / Real.sqrt 3 *
          ((s * t * Real.sin θ + u * v * Real.sin φ) / 2) := by ring
  exact oler_quadrilateral_inequality_of_area_lower_bound hs ht hu hv hArea

/-- **Geometric Oler quadrilateral estimate from a longest diagonal.** The
diagonal `A-C` is assumed longest in each of the two nondegenerate triangles.
The angle-sum hypothesis selects the opposite pair whose sum is at most `π`;
the convex-quadrilateral argument that provides this selection is kept
explicit. -/
theorem oler_quadrilateral_inequality_of_diagonal_data
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (A B C D : P)
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    (hADC : ¬Collinear ℝ ({A, D, C} : Set P))
    (hAB : 1 ≤ dist A B) (hBC : 1 ≤ dist B C)
    (hCD : 1 ≤ dist C D) (hDA : 1 ≤ dist D A)
    (hAB_AC : dist A B ≤ dist A C) (hBC_AC : dist B C ≤ dist A C)
    (hAD_AC : dist A D ≤ dist A C) (hDC_AC : dist D C ≤ dist A C)
    (hAngleSum : ∠ A B C + ∠ A D C ≤ Real.pi) :
    dist A B + dist B C + dist C D + dist D A ≤
      4 / Real.sqrt 3 *
        ((dist A B * dist B C * Real.sin (∠ A B C) +
          dist A D * dist D C * Real.sin (∠ A D C)) / 2) + 2 := by
  have hCB_AC : dist C B ≤ dist A C := by simpa [dist_comm] using hBC_AC
  have hCD_AC : dist C D ≤ dist A C := by simpa [dist_comm] using hDC_AC
  have hθ := pi_div_three_le_angle_of_longest_side hABC hAB_AC hCB_AC
  have hφ := pi_div_three_le_angle_of_longest_side hADC hAD_AC hCD_AC
  simpa [dist_comm, add_comm, add_left_comm, add_assoc] using
    oler_quadrilateral_inequality_of_angle_data hAB hBC hDA hCD hθ hφ hAngleSum

/-- **Signed-area form of the Oler quadrilateral estimate.** For two
counterclockwise nondegenerate triangles sharing a longest diagonal, the
angle-sum condition and unit side separation give the Oler local inequality
with the quadrilateral's signed area. -/
theorem oler_quadrilateral_inequality_of_diagonal_data_of_ccw
    {A B C D : Point2D}
    (hABCnc : ¬Collinear ℝ ({A, B, C} : Set Point2D))
    (hADCnc : ¬Collinear ℝ ({A, D, C} : Set Point2D))
    (hABC : 0 ≤ orient A B C) (hACD : 0 ≤ orient A C D)
    (hAB : 1 ≤ dist A B) (hBC : 1 ≤ dist B C)
    (hCD : 1 ≤ dist C D) (hDA : 1 ≤ dist D A)
    (hAB_AC : dist A B ≤ dist A C) (hBC_AC : dist B C ≤ dist A C)
    (hAD_AC : dist A D ≤ dist A C) (hDC_AC : dist D C ≤ dist A C)
    (hAngleSum : ∠ A B C + ∠ A D C ≤ Real.pi) :
    dist A B + dist B C + dist C D + dist D A ≤
      4 / Real.sqrt 3 * ((orient A B C + orient A C D) / 2) + 2 := by
  have harea := oler_quadrilateral_sine_area_eq_orient_of_ccw hABC hACD
  have hbound := oler_quadrilateral_inequality_of_diagonal_data A B C D
    hABCnc hADCnc hAB hBC hCD hDA hAB_AC hBC_AC hAD_AC hDC_AC hAngleSum
  rw [← harea]
  exact hbound

/-- **Quadratic inversion of the disk Oler bound.** If a nonnegative center
radius `ρ` satisfies the Oler area-and-boundary estimate for `n` unit disks,
then `ρ` is at least the positive root of the corresponding quadratic. This
is the algebraic step from a packing-count upper bound to a container-radius
lower bound. -/
theorem oler_disk_radius_lower_bound {n : ℕ} {ρ : ℝ}
    (hn : 1 ≤ n) (hρ : 0 ≤ ρ)
    (hbound : (n : ℝ) ≤ Real.pi * ρ ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * ρ / 2 + 1) :
    Real.sqrt (3 / 4 + (2 * Real.sqrt 3 / Real.pi) * ((n : ℝ) - 1)) -
        Real.sqrt 3 / 2 ≤ ρ := by
  have hscale : (2 * Real.sqrt 3 / Real.pi) * ((n : ℝ) - 1) ≤
      ρ ^ 2 + Real.sqrt 3 * ρ := by
    have h' : (n : ℝ) - 1 ≤ Real.pi * ρ ^ 2 / (2 * Real.sqrt 3) +
        Real.pi * ρ / 2 := by linarith [hbound]
    have hcoeff : (0 : ℝ) ≤ 2 * Real.sqrt 3 / Real.pi := by positivity
    have h := mul_le_mul_of_nonneg_left h' hcoeff
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hmul : (2 * Real.sqrt 3 / Real.pi) *
        (Real.pi * ρ ^ 2 / (2 * Real.sqrt 3) + Real.pi * ρ / 2) =
        ρ ^ 2 + Real.sqrt 3 * ρ := by
      field_simp [hpi, hsqrt]
    rw [hmul] at h
    exact h
  have hrad : 0 ≤ 3 / 4 + (2 * Real.sqrt 3 / Real.pi) * ((n : ℝ) - 1) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hsquare :
      3 / 4 + (2 * Real.sqrt 3 / Real.pi) * ((n : ℝ) - 1) ≤
        (ρ + Real.sqrt 3 / 2) ^ 2 := by
    have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hscale, hsqrt_sq]
  have hroot :
      Real.sqrt (3 / 4 + (2 * Real.sqrt 3 / Real.pi) * ((n : ℝ) - 1)) ≤
        ρ + Real.sqrt 3 / 2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, hsquare⟩
  linarith

/-- Container-radius form of `oler_disk_radius_lower_bound`: replacing the
center radius by `R - 1` gives an explicit lower bound for the radius of the
container holding unit disks. -/
theorem oler_unit_disk_container_radius_lower_bound {n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hbound : (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * (R - 1) / 2 + 1) :
    1 + (Real.sqrt (3 / 4 + (2 * Real.sqrt 3 / Real.pi) * ((n : ℝ) - 1)) -
      Real.sqrt 3 / 2) ≤ R := by
  have hρbound := oler_disk_radius_lower_bound hn (by linarith [hR]) hbound
  linarith

/-- A rational threshold can be certified directly from the disk Oler
inequality: if the Oler counting expression at `q` is strictly below `n`,
then every admissible center radius is strictly larger than `q`. This is the
reusable exact step for producing rational container-radius certificates. -/
theorem oler_disk_radius_gt_of_threshold {n : ℕ} {ρ q : ℝ}
    (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (hbound : (n : ℝ) ≤ Real.pi * ρ ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * ρ / 2 + 1)
    (hthreshold : Real.pi * q ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * q / 2 + 1 < n) : q < ρ := by
  by_contra hnot
  have hrq : ρ ≤ q := le_of_not_gt hnot
  have hsq : ρ ^ 2 ≤ q ^ 2 := by nlinarith
  have hquadNum := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
  have hquad : Real.pi * ρ ^ 2 / (2 * Real.sqrt 3) ≤
      Real.pi * q ^ 2 / (2 * Real.sqrt 3) :=
    div_le_div_of_nonneg_right hquadNum (by positivity)
  have hlinearNum := mul_le_mul_of_nonneg_left hrq Real.pi_pos.le
  have hlinear : Real.pi * ρ / 2 ≤ Real.pi * q / 2 :=
    div_le_div_of_nonneg_right hlinearNum (by norm_num)
  linarith

/-- Container-radius form of the exact rational-threshold comparison. -/
theorem oler_unit_disk_container_radius_gt_of_threshold {n : ℕ} {R q : ℝ}
    (hR : 1 ≤ R) (hq : 0 ≤ q)
    (hbound : (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * (R - 1) / 2 + 1)
    (hthreshold : Real.pi * q ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * q / 2 + 1 < n) : 1 + q < R := by
  have hρ := oler_disk_radius_gt_of_threshold (ρ := R - 1) (by linarith)
    hq hbound hthreshold
  linarith

/-- Exact rational center-radius thresholds obtained by bounding the two
coefficients of the disk Oler expression. The default branch is only a
convenient total definition; the certified range is `22 ≤ n ≤ 36`. -/
def olerRationalCenterThreshold (n : ℕ) : ℚ :=
  match n with
  | 22 => 39 / 10 | 23 => 4 | 24 => 42 / 10 | 25 => 43 / 10
  | 26 => 44 / 10 | 27 => 45 / 10 | 28 => 46 / 10 | 29 => 47 / 10
  | 30 => 48 / 10 | 31 => 49 / 10 | 32 => 49 / 10 | 33 => 5
  | 34 => 51 / 10 | 35 => 52 / 10 | 36 => 53 / 10
  | _ => 0

/-- On the range 22–36, these simple rational upper bounds hold for the Oler
area and boundary coefficients. The proof uses only certified bounds on π and
the exact inequality `17/10 < √3`. -/
theorem oler_disk_coefficients_rational_upper_bounds :
    Real.pi / (2 * Real.sqrt 3) < (63 / 68 : ℝ) ∧
      Real.pi / 2 < (63 / 40 : ℝ) := by
  have hpi : Real.pi < (63 / 20 : ℝ) := by
    have h := Real.pi_lt_d2
    norm_num at h ⊢
    exact h
  have hsqrt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    by_contra h
    have hsquare : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  constructor
  · rw [div_lt_iff₀ (by positivity : 0 < (2 * Real.sqrt 3 : ℝ))]
    nlinarith [hpi, hsqrt]
  · nlinarith [hpi]

/-- The rational thresholds have strictly smaller Oler count expressions than
their corresponding numbers of disks. All comparisons reduce to exact
rational arithmetic after applying the coefficient bounds above. -/
theorem oler_rational_center_threshold_lt (n : ℕ) (hn₁ : 22 ≤ n) (hn₂ : n ≤ 36) :
    Real.pi * (olerRationalCenterThreshold n : ℝ) ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * (olerRationalCenterThreshold n : ℝ) / 2 + 1 < n := by
  obtain ⟨hquad, hlinear⟩ := oler_disk_coefficients_rational_upper_bounds
  have hq : 0 < (olerRationalCenterThreshold n : ℝ) := by
    interval_cases n <;> norm_num [olerRationalCenterThreshold]
  have hq2 := mul_lt_mul_of_pos_right hquad (sq_pos_of_pos hq)
  have hq1 := mul_lt_mul_of_pos_right hlinear hq
  have hpoly : (63 / 68 : ℝ) * (olerRationalCenterThreshold n : ℝ) ^ 2 +
      (63 / 40 : ℝ) * (olerRationalCenterThreshold n : ℝ) + 1 < n := by
    interval_cases n <;> norm_num [olerRationalCenterThreshold]
  have hquadEq : Real.pi * (olerRationalCenterThreshold n : ℝ) ^ 2 /
        (2 * Real.sqrt 3) =
      (Real.pi / (2 * Real.sqrt 3)) * (olerRationalCenterThreshold n : ℝ) ^ 2 := by ring
  have hlinearEq : Real.pi * (olerRationalCenterThreshold n : ℝ) / 2 =
      (Real.pi / 2) * (olerRationalCenterThreshold n : ℝ) := by ring
  rw [hquadEq, hlinearEq]
  nlinarith

/-- Conditional rational center-radius lower certificates for every `n` from
22 through 36, ready to instantiate once the geometric Oler disk inequality
has been obtained. -/
theorem oler_disk_radius_gt_rational_threshold {n : ℕ} {ρ : ℝ}
    (hn₁ : 22 ≤ n) (hn₂ : n ≤ 36) (hρ : 0 ≤ ρ)
    (hbound : (n : ℝ) ≤ Real.pi * ρ ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * ρ / 2 + 1) :
    (olerRationalCenterThreshold n : ℝ) < ρ :=
  oler_disk_radius_gt_of_threshold hρ (by
    have hq : (0 : ℚ) ≤ olerRationalCenterThreshold n := by
      interval_cases n <;> norm_num [olerRationalCenterThreshold]
    exact_mod_cast hq)
    hbound (oler_rational_center_threshold_lt n hn₁ hn₂)

/-- Corresponding rational container-radius certificates for unit disks. -/
theorem oler_unit_disk_container_radius_gt_rational_threshold
    {n : ℕ} {R : ℝ} (hn₁ : 22 ≤ n) (hn₂ : n ≤ 36) (hR : 1 ≤ R)
    (hbound : (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * (R - 1) / 2 + 1) :
    1 + (olerRationalCenterThreshold n : ℝ) < R := by
  have hρ := oler_disk_radius_gt_rational_threshold hn₁ hn₂ (by linarith) hbound
  linarith

end ComputationalGeometry
