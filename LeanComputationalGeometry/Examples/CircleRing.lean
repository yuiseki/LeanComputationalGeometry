import LeanComputationalGeometry.CircleRing
import LeanComputationalGeometry.Polygon.WindingArea

/-!
# Examples: a circle of six points, and the direction of a square
-/

namespace ComputationalGeometry.Examples

open Point2D Real
open RawPolygon (ofList)

/-- Six points: the area is `3 √3 / 2`, about `83 %` of the disk. -/
theorem hexagon_area : (circleRing 1 6).signedArea = 3 * √3 / 2 := by
  rw [signedArea_circleRing, show 2 * π / ((6 : ℕ) : ℝ) = π / 3 by push_cast; ring, sin_pi_div_three]
  push_cast; ring

/-- The same circle drawn with 24 points is larger. -/
theorem six_lt_twentyfour : (circleRing 1 6).signedArea < (circleRing 1 24).signedArea :=
  signedArea_circleRing_strictMono one_pos (by norm_num) (by norm_num)

/-- The unit square listed clockwise: the sum is `2`, positive. -/
theorem square_isCW : (ofList [mk 0 0, mk 0 1, mk 1 1, mk 1 0]).IsCW := by
  rw [RawPolygon.isCW_iff_sum_trapezoid_x]
  change 0 < ∑ i : Fin 4, _
  rw [Fin.sum_univ_four]
  change (0 : ℝ) < (0 - 0) * (1 + 0) + (1 - 0) * (1 + 1) + (1 - 1) * (0 + 1) + (0 - 1) * (0 + 0)
  norm_num

end ComputationalGeometry.Examples
