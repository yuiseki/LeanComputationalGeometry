import LeanComputationalGeometry.Extremal.Packing
import LeanComputationalGeometry.Extremal.Packing.CircleInCircleReduction
import LeanComputationalGeometry.Extremal.Packing.AreaBound
import LeanComputationalGeometry.Extremal.Packing.MomentBound
import LeanComputationalGeometry.Extremal.Packing.Certificate
import LeanComputationalGeometry.Extremal.Packing.CircleInCircleOptimal
import LeanComputationalGeometry.Extremal.Packing.OlerComplex
import LeanComputationalGeometry.Extremal.Packing.SimplicialComplex
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-! # Examples for finite ball packing -/

namespace ComputationalGeometry.Examples.Packing

open EuclideanGeometry
open MeasureTheory

/-- The finite-complex API retains every edge face of a triangle, even when
the complex has no polygonal boundary. -/
example {n : ℕ} {x : Fin n → Point2D} (K : PlanarSimplicialComplex x)
    {t e : Finset (Fin n)} (ht : t ∈ K.triangles) (he : e ⊆ t) (he2 : e.card = 2) :
    e ∈ K.edges :=
  K.edge_face_of_triangle ht he he2

/-- Pairwise opposite-side signs allow at most two incident triangles. -/
example {α : Type*} [DecidableEq α] (s : Finset α) (side : α → ℝ)
    (hnz : ∀ a ∈ s, side a ≠ 0)
    (hopp : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → side a * side b < 0) :
    s.card ≤ 2 :=
  card_le_two_of_pairwise_negative_products s side hnz hopp

/-- Any open disk contains a point off a prescribed line. -/
example :
    ∃ q ∈ Metric.ball (0 : Point2D) 1,
      orient (Point2D.mk 0 0) (Point2D.mk 1 0) q ≠ 0 := by
  obtain ⟨q, hq, havoid⟩ :=
    PlanarSimplicialComplex.exists_point_in_ball_off_finite_lines
      (p := 0) (r := 1) (by norm_num)
      ({(Point2D.mk 0 0, Point2D.mk 1 0)} : Finset (Point2D × Point2D))
      (by intro ab hab; simp_all [Point2D.mk])
  exact ⟨q, hq, by simpa using havoid (Point2D.mk 0 0, Point2D.mk 1 0) (by simp)⟩

/-- A finite input can be replaced arbitrarily closely by a distinct
configuration with no collinear triple. -/
example {n : ℕ} (x : Fin n → Point2D) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin n → Point2D, Function.Injective y ∧ NoThreeCollinear y ∧
      ∀ i, dist (x i) (y i) < ε :=
  PlanarSimplicialComplex.exists_close_generalPosition_configuration x hε

/-- A finite configuration inside a disk has convex-hull area at most the
area of that disk. -/
example {n : ℕ} (x : Fin n → Point2D) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    (volume (convexHull ℝ (Set.range x))).toReal ≤ Real.pi * ρ ^ 2 :=
  convexHull_volume_le_disk hρ hbound

/-- Heron's identity and the geometric triangle form of Oler's local bound
apply to a rationally scaled `3-4-5` triangle. -/
example :
    4 / Real.sqrt 3 *
        (|orient (Point2D.mk 0 0) (Point2D.mk (5 / 3) 0)
          (Point2D.mk (3 / 5) (4 / 5))| / 2) +
        dist (Point2D.mk 0 0) (Point2D.mk (5 / 3) 0) ≥
      dist (Point2D.mk (5 / 3) 0) (Point2D.mk (3 / 5) (4 / 5)) +
        dist (Point2D.mk (3 / 5) (4 / 5)) (Point2D.mk 0 0) := by
  have hsqrt9 : Real.sqrt 9 = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hsqrt16 : Real.sqrt 16 = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hsqrt25 : Real.sqrt 25 = 5 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  apply oler_triangle_inequality_of_points
  · norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y]
  · norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y]
    rw [hsqrt16, hsqrt9]
    norm_num
  · norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y]
    rw [hsqrt16, hsqrt25, hsqrt9]
    norm_num

noncomputable def unitSquareOlerRing : RawPolygon :=
  olerQuadrilateralRing (Point2D.mk 0 0) (Point2D.mk 1 0)
    (Point2D.mk 1 1) (Point2D.mk 0 1)

theorem unitSquareOlerRing_strictlyConvex : unitSquareOlerRing.StrictlyConvex := by
  change ∀ i j, j ≠ i → j ≠ finRotate 4 i →
    0 < orient (![Point2D.mk 0 0, Point2D.mk 1 0,
      Point2D.mk 1 1, Point2D.mk 0 1] i)
      (![Point2D.mk 0 0, Point2D.mk 1 0,
        Point2D.mk 1 1, Point2D.mk 0 1] (finRotate 4 i))
      (![Point2D.mk 0 0, Point2D.mk 1 0,
        Point2D.mk 1 1, Point2D.mk 0 1] j)
  intro i j hij hnext
  fin_cases i <;> fin_cases j <;>
    norm_num [finRotate_apply, orient_def] at *

/-- Opposite sides of a baseline with interior projections produce a strictly
convex quadrilateral, as certified by the general projection theorem. -/
example : (olerQuadrilateralRing (Point2D.mk 0 0) (Point2D.mk 3 (-1))
    (Point2D.mk 4 0) (Point2D.mk 1 1)).StrictlyConvex := by
  apply olerQuadrilateralRing_strictlyConvex_of_projection_bounds
  · norm_num [Point2D.mk, Point2D.x, Point2D.y]
  · norm_num [dot, sqDist, Point2D.mk, Point2D.x, Point2D.y]
  · norm_num [dot, sqDist, Point2D.mk, Point2D.x, Point2D.y]
  · norm_num [orient_def, Point2D.mk, Point2D.x, Point2D.y]
  · norm_num [orient_def, Point2D.mk, Point2D.x, Point2D.y]

noncomputable def thinOlerRing : RawPolygon :=
  olerQuadrilateralRing (Point2D.mk 0 0) (Point2D.mk 10 0)
    (Point2D.mk 9 (1 / 10)) (Point2D.mk 1 (1 / 10))

/-- A thin rational trapezoid is still strictly convex even though both
diagonals are shorter than its long side. Thus a longest-diagonal hypothesis
cannot cover every convex quadrilateral. -/
theorem thinOlerRing_strictlyConvex : thinOlerRing.StrictlyConvex := by
  change ∀ i j, j ≠ i → j ≠ finRotate 4 i →
    0 < orient (![Point2D.mk 0 0, Point2D.mk 10 0,
      Point2D.mk 9 (1 / 10), Point2D.mk 1 (1 / 10)] i)
      (![Point2D.mk 0 0, Point2D.mk 10 0,
        Point2D.mk 9 (1 / 10), Point2D.mk 1 (1 / 10)] (finRotate 4 i))
      (![Point2D.mk 0 0, Point2D.mk 10 0,
        Point2D.mk 9 (1 / 10), Point2D.mk 1 (1 / 10)] j)
  intro i j hij hnext
  fin_cases i <;> fin_cases j <;>
    norm_num [finRotate_apply, orient_def] at *

example :
    dist (Point2D.mk 0 0) (Point2D.mk 9 (1 / 10)) <
        dist (Point2D.mk 0 0) (Point2D.mk 10 0) ∧
      dist (Point2D.mk 10 0) (Point2D.mk 1 (1 / 10)) <
        dist (Point2D.mk 0 0) (Point2D.mk 10 0) := by
  constructor
  · rw [dist_lt_dist_iff_sqDist]
    norm_num [sqDist, Point2D.mk, Point2D.x, Point2D.y]
  · rw [dist_lt_dist_iff_sqDist]
    norm_num [sqDist, Point2D.mk, Point2D.x, Point2D.y]

/-- The same thin trapezoid has every side at least one but violates the
perimeter estimate `P ≤ 4 A / √3 + 2`; that estimate needs its stated local
geometric hypotheses and is not a theorem for arbitrary convex quadrilaterals. -/
example :
    dist (Point2D.mk 0 0) (Point2D.mk 10 0) +
        dist (Point2D.mk 10 0) (Point2D.mk 9 (1 / 10)) +
        dist (Point2D.mk 9 (1 / 10)) (Point2D.mk 1 (1 / 10)) +
        dist (Point2D.mk 1 (1 / 10)) (Point2D.mk 0 0) >
      4 / Real.sqrt 3 *
        ((orient (Point2D.mk 0 0) (Point2D.mk 10 0) (Point2D.mk 9 (1 / 10)) +
          orient (Point2D.mk 0 0) (Point2D.mk 9 (1 / 10)) (Point2D.mk 1 (1 / 10))) / 2) + 2 := by
  have hAB : dist (Point2D.mk 0 0) (Point2D.mk 10 0) = 10 := by
    rw [dist_eq_sqrt_sqDist]
    norm_num [sqDist, Point2D.mk, Point2D.x, Point2D.y]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hCD : dist (Point2D.mk 9 (1 / 10)) (Point2D.mk 1 (1 / 10)) = 8 := by
    rw [dist_eq_sqrt_sqDist]
    norm_num [sqDist, Point2D.mk, Point2D.x, Point2D.y]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hBC : 1 ≤ dist (Point2D.mk 10 0) (Point2D.mk 9 (1 / 10)) := by
    by_contra h
    have hlt : dist (Point2D.mk 10 0) (Point2D.mk 9 (1 / 10)) < 1 := lt_of_not_ge h
    have hsquare := (dist_lt_iff_sqDist (by norm_num : (0 : ℝ) ≤ 1)).mp hlt
    norm_num [sqDist, Point2D.mk, Point2D.x, Point2D.y] at hsquare
  have hDA : 1 ≤ dist (Point2D.mk 1 (1 / 10)) (Point2D.mk 0 0) := by
    by_contra h
    have hlt : dist (Point2D.mk 1 (1 / 10)) (Point2D.mk 0 0) < 1 := lt_of_not_ge h
    have hsquare := (dist_lt_iff_sqDist (by norm_num : (0 : ℝ) ≤ 1)).mp hlt
    norm_num [sqDist, Point2D.mk, Point2D.x, Point2D.y] at hsquare
  have harea :
      (orient (Point2D.mk 0 0) (Point2D.mk 10 0) (Point2D.mk 9 (1 / 10)) +
        orient (Point2D.mk 0 0) (Point2D.mk 9 (1 / 10)) (Point2D.mk 1 (1 / 10))) / 2 =
        (9 / 10 : ℝ) := by
    norm_num [orient_def, cross, Point2D.mk, Point2D.x, Point2D.y]
  have hsqrt : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hcoef : 4 / Real.sqrt 3 < 4 := by
    apply (div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
    nlinarith
  have hbound :
      4 / Real.sqrt 3 * ((orient (Point2D.mk 0 0) (Point2D.mk 10 0) (Point2D.mk 9 (1 / 10)) +
        orient (Point2D.mk 0 0) (Point2D.mk 9 (1 / 10)) (Point2D.mk 1 (1 / 10))) / 2) + 2 < 6 := by
    rw [harea]
    calc
      _ < 4 * (9 / 10 : ℝ) + 2 := by
        gcongr
      _ < 6 := by norm_num
  rw [hAB, hCD]
  linarith

/-- The Oler angle estimate includes the endpoint at sixty degrees. -/
example : Real.sqrt 3 / 2 ≤ Real.sin (2 * Real.pi / 3) := by
  exact sin_pi_div_three_le_of_mem_middle_third
    (by linarith [Real.pi_pos]) (by ring_nf; linarith [Real.pi_pos])

/-- Opposite quadrilateral angles summing to `π` fit the same sine estimate. -/
example :
    Real.sqrt 3 / 2 ≤ Real.sin (Real.pi / 3) ∧
      Real.sqrt 3 / 2 ≤ Real.sin (2 * Real.pi / 3) := by
  exact sin_pi_div_three_le_of_two_angles
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by rw [show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring])

/-- The angle-pair selector applies to two equilateral triangles. -/
example :
    Real.pi / 3 + Real.pi / 3 ≤ Real.pi ∨
      (Real.pi / 3 + Real.pi / 3) + (Real.pi / 3 + Real.pi / 3) ≤ Real.pi := by
  exact oler_choose_angle_pair_of_two_triangle_sums
    (by ring_nf) (by ring_nf)

/-- The square's signed double area is independent of its diagonal split. -/
example :
    orient (Point2D.mk 0 0) (Point2D.mk 1 0) (Point2D.mk 1 1) +
      orient (Point2D.mk 0 0) (Point2D.mk 1 1) (Point2D.mk 0 1) =
    orient (Point2D.mk 0 0) (Point2D.mk 1 0) (Point2D.mk 0 1) +
      orient (Point2D.mk 1 0) (Point2D.mk 1 1) (Point2D.mk 0 1) := by
  exact orient_sum_eq_of_quadrilateral_diagonal

/-- Strict convexity of the unit square supplies all four counterclockwise
triangle orientations needed by the two Oler diagonal splits. -/
example :
    0 < orient (Point2D.mk 0 0) (Point2D.mk 1 0) (Point2D.mk 1 1) ∧
      0 < orient (Point2D.mk 0 0) (Point2D.mk 1 1) (Point2D.mk 0 1) ∧
      0 < orient (Point2D.mk 1 0) (Point2D.mk 1 1) (Point2D.mk 0 1) ∧
      0 < orient (Point2D.mk 1 0) (Point2D.mk 0 1) (Point2D.mk 0 0) := by
  apply RawPolygon.StrictlyConvex.quadrilateral_diagonal_orientations
    (A := Point2D.mk 0 0) (B := Point2D.mk 1 0)
    (C := Point2D.mk 1 1) (D := Point2D.mk 0 1)
  exact unitSquareOlerRing_strictlyConvex

/-- A convex square supplies the angle-pair choice needed for Oler's local
quadrilateral estimate, including the alternate-diagonal branch. -/
example :
    ∠ (Point2D.mk 0 0) (Point2D.mk 1 0) (Point2D.mk 1 1) +
          ∠ (Point2D.mk 0 0) (Point2D.mk 0 1) (Point2D.mk 1 1) ≤ Real.pi ∨
      ∠ (Point2D.mk 1 0) (Point2D.mk 0 0) (Point2D.mk 0 1) +
          ∠ (Point2D.mk 1 0) (Point2D.mk 1 1) (Point2D.mk 0 1) ≤ Real.pi := by
  simpa [unitSquareOlerRing] using
    (unitSquareOlerRing_strictlyConvex.quadrilateral_opposite_angle_sum_choice)

/-- The integrated local Oler estimate applies to the unit square: both
diagonals dominate its unit sides, and its signed double area is `2`. -/
example :
    4 ≤ 4 / Real.sqrt 3 *
      ((orient (Point2D.mk 0 0) (Point2D.mk 1 0) (Point2D.mk 1 1) +
        orient (Point2D.mk 0 0) (Point2D.mk 1 1) (Point2D.mk 0 1)) / 2) + 2 := by
  have h := unitSquareOlerRing_strictlyConvex.oler_local_estimate_of_both_diagonals_longest
    (hAB := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hBC := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hCD := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hDA := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hAB_AC := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hBC_AC := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hCD_AC := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hDA_AC := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hAB_BD := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hBC_BD := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hCD_BD := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
    (hDA_BD := by norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y])
  norm_num [dist_eq_sqrt_sqDist, sqDist, Point2D.mk, Point2D.x, Point2D.y,
    orient_def, cross] at h ⊢
  have hsqrt3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hcoef : 2 ≤ 4 / Real.sqrt 3 := (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
    (by nlinarith)
  linarith

/-- Both diagonal triangulations of the unit square have the same total
sine-area, via the signed-area bridge for counterclockwise triangles. -/
example :
    let A : Point2D := Point2D.mk 0 0
    let B : Point2D := Point2D.mk 1 0
    let C : Point2D := Point2D.mk 1 1
    let D : Point2D := Point2D.mk 0 1
    dist A B * dist B C * Real.sin (∠ A B C) +
      dist A D * dist D C * Real.sin (∠ A D C) =
    dist B C * dist C D * Real.sin (∠ B C D) +
      dist B A * dist A D * Real.sin (∠ B A D) := by
  apply oler_quadrilateral_sine_area_diagonal_eq <;>
    norm_num [orient, cross]

/-- The angle-data theorem gives the quadrilateral estimate for a right-angle
split with unit side lengths. -/
example :
    4 ≤ 4 / Real.sqrt 3 *
      ((Real.sin (Real.pi / 2) + Real.sin (Real.pi / 2)) / 2) + 2 := by
  have h := oler_quadrilateral_inequality_of_angle_data
    (s := 1) (t := 1) (u := 1) (v := 1)
    (θ := Real.pi / 2) (φ := Real.pi / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring])
  norm_num [Real.sin_pi_div_two] at h
  simpa [Real.sin_pi_div_two] using h

/-- The Oler triangle estimate applies to a concrete nondegenerate 3-4-5 triangle. -/
example : 4 / Real.sqrt 3 * 6 + 5 ≥ 4 + 3 := by
  exact oler_triangle_inequality_of_heron
    (a := 5) (b := 4) (c := 3) (A := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

open ComputationalGeometry MeasureTheory
open Pointwise

example {n : ℕ} {R : ℝ} {x : Fin n → Point2D}
    (hn22 : 22 ≤ n) (hn36 : n ≤ 36)
    (h : IsCircleInCirclePacking R x) :
    (4 : ℝ) ≤ R ∧ (25 ≤ n → (5 : ℝ) ≤ R) ∧ (n = 36 → (6 : ℝ) ≤ R) :=
  circleInCircle_lower_bounds_22_to_36 hn22 hn36 h

example {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) :
    (Nat.sqrt (n * 1000000) : ℝ) / 1000 ≤ R :=
  circleInCircle_milli_lower_bound hn h

example {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (R : ℝ) :
    (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      smallCirclePackingOptimalRadius n ≤ R :=
  exists_circleInCirclePacking_iff_smallCirclePackingOptimalRadius hn1 hn7 R

example (x y : Point2D) (s : ℝ) (hs : 0 ≤ s) :
    Disjoint (Metric.ball x 0) (Metric.ball y s) := by
  exact (disjoint_ball_ball_iff_of_nonneg (x := x) (y := y)
    (r := 0) (s := s) (by norm_num) hs).2 (Or.inl rfl)

example (x y : Point2D) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Disjoint (Metric.ball x r) (Metric.ball y s) ↔ r + s ≤ dist x y := by
  rw [disjoint_ball_ball_iff_of_nonneg hr.le hs.le]
  simp [ne_of_gt hr, ne_of_gt hs]

example (z : ℂ) : 0 ≤ ComputationalGeometry.normalizedArgument z ∧
    ComputationalGeometry.normalizedArgument z ≤ 2 * Real.pi :=
  ComputationalGeometry.normalizedArgument_mem z

example (z : ℂ) :
    (ComputationalGeometry.normalizedArgument z : Real.Angle) = z.arg :=
  ComputationalGeometry.normalizedArgument_coe_angle z

example {n : ℕ} (x : Fin n → Point2D) :
    (ComputationalGeometry.angularOrder x).length = n :=
  ComputationalGeometry.angularOrder_length x

example {n : ℕ} (x : Fin n → Point2D) :
    List.Pairwise (· ≤ ·) (ComputationalGeometry.angularOrder x) :=
  ComputationalGeometry.angularOrder_pairwise x

example {n : ℕ} (x : Fin n → Point2D) :
    List.Nodup (ComputationalGeometry.angularOrder x) :=
  ComputationalGeometry.angularOrder_nodup x

example {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Point2D) :
    ∃ eFirst eLast, (ComputationalGeometry.angularOrder x).head? = some eFirst ∧
      eLast = (ComputationalGeometry.angularOrder x).getLast
        (List.ne_nil_of_length_pos (by
          have hlen := ComputationalGeometry.angularOrder_length x
          omega)) ∧
      (ofLex eFirst).2 ≠ (ofLex eLast).2 :=
  ComputationalGeometry.angularArguments_endpoint_indices_ne hn x

example {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Point2D) :
    ∃ i j, i ≠ j ∧
      2 * Real.pi + ComputationalGeometry.normalizedArgument (x j).toComplex -
        ComputationalGeometry.normalizedArgument (x i).toComplex ∈
          ComputationalGeometry.angularGaps x :=
  ComputationalGeometry.exists_distinctIndices_of_wraparoundAngularGap hn x

example {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Point2D) {gap : ℝ}
    (hgap : gap ∈ ComputationalGeometry.angularGaps x) :
    ∃ i j, i ≠ j ∧
      (gap = ComputationalGeometry.normalizedArgument (x j).toComplex -
          ComputationalGeometry.normalizedArgument (x i).toComplex ∨
        gap = 2 * Real.pi + ComputationalGeometry.normalizedArgument (x j).toComplex -
          ComputationalGeometry.normalizedArgument (x i).toComplex) :=
  ComputationalGeometry.exists_distinctIndices_of_angularGap_mem hn x hgap

example {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Point2D) :
    ∃ i j, i ≠ j ∧
      (0 ≤ ComputationalGeometry.normalizedArgument (x j).toComplex -
          ComputationalGeometry.normalizedArgument (x i).toComplex ∧
        ComputationalGeometry.normalizedArgument (x j).toComplex -
          ComputationalGeometry.normalizedArgument (x i).toComplex ≤
          2 * Real.pi / (n : ℝ) ∨
        0 ≤ 2 * Real.pi + ComputationalGeometry.normalizedArgument (x j).toComplex -
          ComputationalGeometry.normalizedArgument (x i).toComplex ∧
        2 * Real.pi + ComputationalGeometry.normalizedArgument (x j).toComplex -
          ComputationalGeometry.normalizedArgument (x i).toComplex ≤
          2 * Real.pi / (n : ℝ)) :=
  ComputationalGeometry.exists_distinctIndices_angularGap_le_average hn x

example {n : ℕ} (x : Fin n → Point2D) {e₁ e₂ : ℝ ×ₗ Fin n}
    (h : (e₁, e₂) ∈ ComputationalGeometry.linearGapPairs
      (ComputationalGeometry.angularOrder x)) :
    (ofLex e₁).2 ≠ (ofLex e₂).2 :=
  ComputationalGeometry.angularGapPair_indices_ne x h

example {n : ℕ} (x : Fin n → Point2D) :
    (ComputationalGeometry.angularArguments x).length = n :=
  ComputationalGeometry.angularArguments_length x

example {n : ℕ} (x : Fin n → Point2D) :
    List.Pairwise (· ≤ ·) (ComputationalGeometry.angularArguments x) :=
  ComputationalGeometry.angularArguments_pairwise x

example {n : ℕ} (x : Fin n → Point2D) {θ : ℝ}
    (hθ : θ ∈ ComputationalGeometry.angularArguments x) :
    0 ≤ θ ∧ θ ≤ 2 * Real.pi :=
  ComputationalGeometry.angularArguments_mem x hθ

example {n : ℕ} (hn : 0 < n) (x : Fin n → Point2D) :
    0 ≤ (ComputationalGeometry.angularArguments x).head! ∧
      ComputationalGeometry.lastValue (ComputationalGeometry.angularArguments x) ≤
        2 * Real.pi :=
  ComputationalGeometry.angularArguments_endpoints_mem hn x

example (a b c : ℝ) :
    ComputationalGeometry.cyclicGapSum [a, b, c] = 2 * Real.pi :=
  ComputationalGeometry.cyclicGapSum_eq_two_pi (l := [a, b, c]) (by simp)

example {l : List ℝ} (h : List.Pairwise (· ≤ ·) l) :
    0 ≤ ComputationalGeometry.linearGapSum l :=
  ComputationalGeometry.linearGapSum_nonneg h

example {l : List ℝ} (hsort : List.Pairwise (· ≤ ·) l)
    (hhead : 0 ≤ l.head!)
    (hlast : ComputationalGeometry.lastValue l ≤ 2 * Real.pi) :
    0 ≤ ComputationalGeometry.cyclicGapSum l :=
  ComputationalGeometry.cyclicGapSum_nonneg hsort hhead hlast

example {l : List ℝ} (hne : l ≠ []) :
    (ComputationalGeometry.cyclicGaps l).length = l.length :=
  ComputationalGeometry.cyclicGaps_length hne

example {l : List ℝ} (hne : l ≠ []) :
    (ComputationalGeometry.cyclicGaps l).sum = 2 * Real.pi :=
  ComputationalGeometry.cyclicGaps_sum hne

example {l : List ℝ} (hne : l ≠ []) :
    2 * Real.pi + l.head! - ComputationalGeometry.lastValue l ∈
      ComputationalGeometry.cyclicGaps l :=
  ComputationalGeometry.cyclicGaps_wrap_mem hne

example {l : List ℝ} (hne : l ≠ []) :
    ∃ a ∈ l, a ≤ l.sum / (l.length : ℝ) :=
  ComputationalGeometry.exists_mem_le_average hne

example {l : List ℝ} {gap : ℝ} (hgap : gap ∈ ComputationalGeometry.linearGaps l) :
    ∃ a b, (a, b) ∈ ComputationalGeometry.linearGapPairs l ∧ gap = b - a :=
  ComputationalGeometry.exists_linearGapPair_of_mem hgap

example {α : Type*} {l : List α} (hl : l.Nodup) {a b : α}
    (h : (a, b) ∈ ComputationalGeometry.linearGapPairs l) : a ≠ b :=
  ComputationalGeometry.ne_of_mem_linearGapPairs hl h

example {n : ℕ} (x : Fin n → Point2D) {gap : ℝ}
    (hgap : gap ∈ ComputationalGeometry.linearGaps
      (ComputationalGeometry.angularArguments x)) :
    ∃ e₁ e₂, (e₁, e₂) ∈ ComputationalGeometry.linearGapPairs
      (ComputationalGeometry.angularOrder x) ∧
      gap = (ofLex e₂).1 - (ofLex e₁).1 :=
  ComputationalGeometry.exists_adjacentAngularEntries_of_linearGap_mem x hgap

example {n : ℕ} (x : Fin n → Point2D) {gap : ℝ}
    (hgap : gap ∈ ComputationalGeometry.linearGaps
      (ComputationalGeometry.angularArguments x)) :
    ∃ i j, i ≠ j ∧ gap = ComputationalGeometry.normalizedArgument
        (x j).toComplex - ComputationalGeometry.normalizedArgument (x i).toComplex :=
  ComputationalGeometry.exists_distinctIndices_of_linearAngularGap x hgap

example {n : ℕ} (hn : 0 < n) (x : Fin n → Point2D) :
    ∃ gap ∈ ComputationalGeometry.angularGaps x,
      gap ≤ 2 * Real.pi / (n : ℝ) :=
  ComputationalGeometry.exists_angularGap_le_average hn x

example {l : List ℝ} (hsort : List.Pairwise (· ≤ ·) l)
    (hhead : 0 ≤ l.head!)
    (hlast : ComputationalGeometry.lastValue l ≤ 2 * Real.pi) :
    List.Forall (fun gap => 0 ≤ gap) (ComputationalGeometry.cyclicGaps l) :=
  ComputationalGeometry.cyclicGaps_nonneg hsort hhead hlast

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Feasibility at a prescribed separation in a dilated compact region is
equivalent to comparing with its attained maximin separation. -/
example {K : Set E} {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K) (hne : K.Nonempty)
    {c δ : ℝ} (hc : 0 < c) :
    (∃ x : Fin n → E, IsSep (c • K) δ x) ↔
      δ ≤ c * maxSeparation (K := K) (n := n) hn hK hne :=
  exists_isSep_smul_iff hn hK hne hc

example {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 < R) :
    (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      2 ≤ (R - 1) * unitDiskMaxSeparation n hn :=
  exists_circleInCirclePacking_iff_unitDiskMaxSeparation hn hR

example {n : ℕ} (hn : 2 ≤ n) :
    (∃ x : Fin n → Point2D, IsCircleInCirclePacking 3 x) ↔
      1 + 2 / unitDiskMaxSeparation n hn ≤ 3 :=
  exists_circleInCirclePacking_iff_unitDiskOptimalRadius hn

example (x : Point2D) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi :=
  volume_planarBall x r

example {n : ℕ} {r : ℝ} {x : Fin n → Point2D} {K : Set Point2D}
    (hsub : ∀ i, Metric.ball (x i) r ⊆ K)
    (hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint
      (fun i => Metric.ball (x i) r)) :
    (Fintype.card (Fin n) : ENNReal) *
        (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) ≤ volume K :=
  sum_volume_planarBall_le hsub hdisj

example {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) :
    (n : ENNReal) * ENNReal.ofReal Real.pi ≤
      ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi :=
  circleInCircle_area_bound hn h

example {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) : Real.sqrt n ≤ R :=
  sqrt_card_le_of_circleInCirclePacking hn h

example {n : ℕ} (hn : 22 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) : 4 ≤ R := by
  have harea := circleInCircle_natSqrt_lower_bound (by omega : 1 ≤ n) h
  have hfloor : (4 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
    exact_mod_cast (Nat.le_sqrt.mpr (by omega : 4 * 4 ≤ n))
  exact hfloor.trans harea

example {n : ℕ} (hn : 25 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) : 5 ≤ R := by
  have harea := circleInCircle_natSqrt_lower_bound (by omega : 1 ≤ n) h
  have hfloor : (5 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
    exact_mod_cast (Nat.le_sqrt.mpr (by omega : 5 * 5 ≤ n))
  exact hfloor.trans harea

example {n : ℕ} (hn : 36 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) : 6 ≤ R := by
  have harea := circleInCircle_natSqrt_lower_bound (by omega : 1 ≤ n) h
  have hfloor : (6 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
    exact_mod_cast (Nat.le_sqrt.mpr (by omega : 6 * 6 ≤ n))
  exact hfloor.trans harea

example {n : ℕ} {x : Fin n → Point2D} :
    (∑ i, ∑ j, ‖x i - x j‖ ^ 2) =
      2 * ((n : ℝ) * (∑ i, ‖x i‖ ^ 2) - ‖∑ i, x i‖ ^ 2) :=
  sum_ordered_dist_sq x

example {n : ℕ} (x : Fin n → Point2D) :
    (∑ i, ∑ j, ‖x i - x j‖ ^ 2) =
      2 * (∑ i, ∑ j, if i < j then ‖x i - x j‖ ^ 2 else 0) :=
  sum_unordered_dist_sq x

example {n : ℕ} (x : Fin n → Point2D) {δ ρ : ℝ}
    (hnorm : ∀ i, ‖x i‖ = ρ)
    (hcentroid : ∑ i, x i = 0)
    (hequidistant : ∀ i j, i ≠ j → dist (x i) (x j) = δ) :
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 = (n : ℝ) ^ 2 * ρ ^ 2 :=
  moment_separation_bound_eq_of_boundary_centroid_equidistant
    x hnorm hcentroid hequidistant

example {n : ℕ} {x : Fin n → Point2D} {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖)
    (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (n : ℝ) ^ 2 * ρ ^ 2 :=
  moment_separation_bound x hδ hρ hsep hbound

example {n : ℕ} (hn : 2 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) :
    1 + Real.sqrt (2 * ((n : ℝ) - 1) / n) ≤ R :=
  moment_lower_bound_of_circleInCirclePacking hn h

private def validCertificate : CirclePackingCertificate where
  n := 2
  declaredN := 2
  denominator := 1
  radiusNumerator := 3
  centers := ![(-1, 0), (1, 0)]

private def importedLeapsN1Certificate : CirclePackingCertificate where
  n := 1
  declaredN := 1
  denominator := 1
  radiusNumerator := 1
  centers := ![(0, 0)]

private def importedLeapsN2Certificate : CirclePackingCertificate where
  n := 2
  declaredN := 2
  denominator := 1
  radiusNumerator := 2
  centers := ![(-1, 0), (1, 0)]

private def importedRationalSquareCertificate : CirclePackingCertificate where
  n := 4
  declaredN := 4
  denominator := 2
  radiusNumerator := 5
  centers := ![(-2, -2), (2, -2), (-2, 2), (2, 2)]

private def overlappingCertificate : CirclePackingCertificate where
  n := 2
  declaredN := 2
  denominator := 1
  radiusNumerator := 3
  centers := ![(0, 0), (0, 0)]

private def duplicateCenterCertificate : CirclePackingCertificate where
  n := 2
  declaredN := 2
  denominator := 1
  radiusNumerator := 3
  centers := ![(1, 0), (1, 0)]

private def wrongCountCertificate : CirclePackingCertificate where
  n := 2
  declaredN := 3
  denominator := 1
  radiusNumerator := 3
  centers := ![(-1, 0), (1, 0)]

private def zeroDenominatorCertificate : CirclePackingCertificate where
  n := 1
  declaredN := 1
  denominator := 0
  radiusNumerator := 3
  centers := ![(0, 0)]

private def tooSmallRadiusCertificate : CirclePackingCertificate where
  n := 1
  declaredN := 1
  denominator := 2
  radiusNumerator := 1
  centers := ![(0, 0)]

private def outsideContainerCertificate : CirclePackingCertificate where
  n := 1
  declaredN := 1
  denominator := 1
  radiusNumerator := 3
  centers := ![(3, 0)]

example : checkCirclePacking validCertificate = true := by decide
example : checkCirclePacking importedLeapsN1Certificate = true := by decide
example : checkCirclePacking importedLeapsN2Certificate = true := by decide
example : checkCirclePacking importedRationalSquareCertificate = true := by decide
example : checkCirclePacking overlappingCertificate = false := by decide
example : checkCirclePacking duplicateCenterCertificate = false := by decide
example : checkCirclePacking wrongCountCertificate = false := by decide
example : checkCirclePacking zeroDenominatorCertificate = false := by decide
example : checkCirclePacking tooSmallRadiusCertificate = false := by decide
example : checkCirclePacking outsideContainerCertificate = false := by decide

example (c : CirclePackingCertificate) (h : checkCirclePacking c = true) :
    ∃ x : Fin c.n → Point2D,
      IsCircleInCirclePacking ((c.radiusNumerator : ℝ) / c.denominator) x :=
  checkCirclePacking_sound c h

example (R : ℝ) :
    (∃ x : Fin 2 → Point2D, IsCircleInCirclePacking R x) ↔ 2 ≤ R :=
  exists_circleInCirclePacking_two_iff R

example (R : ℝ) :
    (∃ x : Fin 3 → Point2D, IsCircleInCirclePacking R x) ↔
      1 + 2 / Real.sqrt 3 ≤ R :=
  exists_circleInCirclePacking_three_iff R

example (R : ℝ) :
    (∃ x : Fin 4 → Point2D, IsCircleInCirclePacking R x) ↔
      1 + Real.sqrt 2 ≤ R :=
  exists_circleInCirclePacking_four_iff R

example (R : ℝ) :
    (∃ x : Fin 6 → Point2D, IsCircleInCirclePacking R x) ↔ 3 ≤ R :=
  exists_circleInCirclePacking_six_iff R

example (R : ℝ) :
    (∃ x : Fin 7 → Point2D, IsCircleInCirclePacking R x) ↔ 3 ≤ R :=
  exists_circleInCirclePacking_seven_iff R

example (R : ℝ) :
    (∃ x : Fin 5 → Point2D, IsCircleInCirclePacking R x) ↔
      1 + 1 / Real.sin (Real.pi / 5) ≤ R :=
  exists_circleInCirclePacking_five_iff R

example (R : ℝ) :
    (∃ x : Fin 1 → Point2D, IsCircleInCirclePacking R x) ↔ 1 ≤ R :=
  exists_circleInCirclePacking_one_iff R

example (p : Point2D) (hp : p ≠ 0) :
    ∃ θ : ℝ, 0 < ‖p‖ ∧
      p = ‖p‖ • Point2D.mk (Real.cos θ) (Real.sin θ) :=
  Point2D.exists_polar p hp

example {p q : Point2D} (hp : p ≠ 0) (hq : q ≠ 0) :
    (Complex.arg (p.toComplex / q.toComplex) : Real.Angle) =
      Complex.arg p.toComplex - Complex.arg q.toComplex :=
  Point2D.arg_div_coe_angle hp hq

example {p q : Point2D} (hp : p ≠ 0) (hq : q ≠ 0) :
    InnerProductGeometry.angle p q = |Complex.arg (p.toComplex / q.toComplex)| :=
  Point2D.angle_eq_abs_arg_div hp hq

example {p q : Point2D} (hp : p ≠ 0) (hq : q ≠ 0) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi)
    (hgap : δ = normalizedArgument q.toComplex - normalizedArgument p.toComplex ∨
      δ = 2 * Real.pi + normalizedArgument q.toComplex -
        normalizedArgument p.toComplex) :
    InnerProductGeometry.angle p q ≤ δ :=
  Point2D.angle_le_of_normalizedArgument_gap hp hq hδ0 hδπ hgap

example {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Point2D)
    (hnz : ∀ i, x i ≠ 0) :
    ∃ i j, i ≠ j ∧
      InnerProductGeometry.angle (x i) (x j) ≤ 2 * Real.pi / (n : ℝ) :=
  ComputationalGeometry.exists_distinctIndices_angle_le_average hn x hnz

example {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : Fin n → Point2D) (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    ∃ i j, i ≠ j ∧
      dist (x i) (x j) ≤ ρ * max 1 (2 * Real.sin (Real.pi / (n : ℝ))) :=
  ComputationalGeometry.exists_pair_dist_le_of_ball hn hρ x hbound

example {n : ℕ} (hn : 2 ≤ n) :
    unitDiskMaxSeparation n hn ≤ max 1 (2 * Real.sin (Real.pi / (n : ℝ))) :=
  unitDiskMaxSeparation_le_angularBound hn

example {n : ℕ} (hn : 2 ≤ n) :
    0 < unitDiskMaxPackingRadius n hn :=
  unitDiskMaxPackingRadius_pos hn

example {n : ℕ} (hn : 2 ≤ n) : 0 < unitDiskContainerScale n hn := by
  dsimp [unitDiskContainerScale]
  exact inv_pos.mpr (unitDiskMaxPackingRadius_pos hn)

example {n : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ n) :
    unitDiskContainerScale n hn ≤ unitDiskContainerScale n hm := by
  exact unitDiskContainerScale_mono hn hm le_rfl

example {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    (∃ x : Fin n → Point2D,
      IsBallPacking (c • Metric.closedBall (0 : Point2D) 1) 1 x) ↔
      unitDiskContainerScale n hn ≤ c :=
  exists_unitDiskPacking_iff_scale hn hc

example {c : ℝ} (hc : 0 < c) :
    (∃ x : Fin 1 → Point2D,
      IsBallPacking (c • Metric.closedBall (0 : Point2D) 1) 1 x) ↔
      1 ≤ c :=
  exists_unitDiskPacking_one_iff_scale hc

example : LeapsInBoundsCompat.RadicalLowerBound 4 [(1, 1), (1, 2)] 1 :=
  LeapsInBoundsCompat.radicalLowerBound_four

example : LeapsInBoundsCompat.RadicalUpperBound 4 [(1, 1), (1, 2)] 1 :=
  LeapsInBoundsCompat.radicalUpperBound_four

example : LeapsInBoundsCompat.RadicalLowerBound 6 [(3, 1)] 1 :=
  LeapsInBoundsCompat.radicalLowerBound_six

example : LeapsInBoundsCompat.RadicalUpperBound 6 [(3, 1)] 1 :=
  LeapsInBoundsCompat.radicalUpperBound_six

example : LeapsInBoundsCompat.RadicalLowerBound 7 [(3, 1)] 1 :=
  LeapsInBoundsCompat.radicalLowerBound_seven

example : LeapsInBoundsCompat.RadicalUpperBound 7 [(3, 1)] 1 :=
  LeapsInBoundsCompat.radicalUpperBound_seven

example : LeapsInBoundsCompat.LowerBound 1 1 :=
  LeapsInBoundsCompat.lowerBound_one

example : LeapsInBoundsCompat.UpperBound 1 1 :=
  LeapsInBoundsCompat.upperBound_one

example : LeapsInBoundsCompat.LowerBound 2 2 :=
  LeapsInBoundsCompat.lowerBound_two

example : LeapsInBoundsCompat.UpperBound 2 2 :=
  LeapsInBoundsCompat.upperBound_two

example : LeapsInBoundsCompat.LowerBound 3 (1 + 2 / Real.sqrt 3) :=
  LeapsInBoundsCompat.lowerBound_three

example : LeapsInBoundsCompat.UpperBound 3 (1 + 2 / Real.sqrt 3) :=
  LeapsInBoundsCompat.upperBound_three

example : LeapsInBoundsCompat.LowerBound 4 (1 + Real.sqrt 2) :=
  LeapsInBoundsCompat.lowerBound_four

example : LeapsInBoundsCompat.UpperBound 4 (1 + Real.sqrt 2) :=
  LeapsInBoundsCompat.upperBound_four

example : LeapsInBoundsCompat.LowerBound 5 (1 + 1 / Real.sin (Real.pi / 5)) :=
  LeapsInBoundsCompat.lowerBound_five

example : LeapsInBoundsCompat.UpperBound 5 (1 + 1 / Real.sin (Real.pi / 5)) :=
  LeapsInBoundsCompat.upperBound_five

example : LeapsInBoundsCompat.LowerBound 6 3 :=
  LeapsInBoundsCompat.lowerBound_six

example : LeapsInBoundsCompat.UpperBound 6 3 :=
  LeapsInBoundsCompat.upperBound_six

example : LeapsInBoundsCompat.LowerBound 7 3 :=
  LeapsInBoundsCompat.lowerBound_seven

example : LeapsInBoundsCompat.UpperBound 7 3 :=
  LeapsInBoundsCompat.upperBound_seven

example {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (h : ∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) :
    1 + 2 / max 1 (2 * Real.sin (Real.pi / (n : ℝ))) ≤ R :=
  exists_circleInCirclePacking_angular_lower_bound hn h

example {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    1 ≤ 2 * Real.sin (Real.pi / (n : ℝ)) :=
  one_le_two_sin_pi_div_n hn2 hn6

example {n : ℕ} (hn : 6 ≤ n) :
    2 * Real.sin (Real.pi / (n : ℝ)) ≤ 1 :=
  two_sin_pi_div_n_le_one hn

example {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    1 + 1 / Real.sin (Real.pi / (n : ℝ)) ≤ R :=
  circleInCircle_chord_lower_bound hn2 hn6 h

example {n : ℕ} (hn : 6 ≤ n) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    3 ≤ R :=
  circleInCircle_three_lower_bound hn h

example {p q : Point2D} (h : ‖p‖ = ‖q‖) :
    dist p q = 2 * ‖p‖ * Real.sin (InnerProductGeometry.angle p q / 2) :=
  dist_eq_two_mul_radius_sin_half_angle p q h

example {p q : Point2D} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hp : ‖p‖ ≤ ρ) (hq : ‖q‖ ≤ ρ) :
    dist p q ≤ ρ * max 1 (2 * Real.sin (InnerProductGeometry.angle p q / 2)) :=
  norm_sub_le_radial_angle_bound p q hρ hp hq

example {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ i j : Fin n, i ≠ j →
      2 * ρ * Real.sin (Real.pi / (n : ℝ)) ≤
        dist (regularPolygonPoint ρ i) (regularPolygonPoint ρ j)) ∧
    ∃ i j : Fin n, i ≠ j ∧
      dist (regularPolygonPoint ρ i) (regularPolygonPoint ρ j) =
        2 * ρ * Real.sin (Real.pi / (n : ℝ)) :=
  regularPolygon_minimum_distance hn hρ

example {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : Point2D ≃ₗᵢ[ℝ] Point2D) :
    (∀ i j : Fin n, i ≠ j →
      2 * ρ * Real.sin (Real.pi / (n : ℝ)) ≤
        dist (f (regularPolygonPoint ρ i)) (f (regularPolygonPoint ρ j))) ∧
    ∃ i j : Fin n, i ≠ j ∧
      dist (f (regularPolygonPoint ρ i)) (f (regularPolygonPoint ρ j)) =
        2 * ρ * Real.sin (Real.pi / (n : ℝ)) :=
  regularPolygon_minimum_distance_isometry hn hρ f

example : ∃! w : Fin 3, w ∈ ({0, 1, 2} : Finset (Fin 3)) ∧
    w ∉ ({0, 1} : Finset (Fin 3)) := by
  exact PlanarSimplicialComplex.existsUnique_thirdVertex
    (e := {0, 1}) (t := {0, 1, 2}) (by decide) (by decide) (by decide)

end ComputationalGeometry.Examples.Packing
