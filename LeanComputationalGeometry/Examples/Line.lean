import LeanComputationalGeometry.Line
import LeanComputationalGeometry.Exact

/-!
# Lines, worked

- `(3, 3)` is on the line through `(0, 0)` and `(1, 1)`, decided exactly by `orientI`, and
  `(3, 4)` is not;
- the diagonals `y = x` and `y = 2 - x` meet at `(1, 1)` and nowhere else.
-/

namespace ComputationalGeometry.Examples.Line

open ComputationalGeometry

theorem ne_o_e : (IPoint.toPoint2D ⟨0, 0⟩) ≠ IPoint.toPoint2D ⟨1, 1⟩ := by
  intro h; have := congrArg Point2D.x h; norm_num at this

example : (IPoint.toPoint2D ⟨3, 3⟩) ∈ line[ℝ, IPoint.toPoint2D ⟨0, 0⟩, IPoint.toPoint2D ⟨1, 1⟩] := by
  rw [mem_line_iff_orient ne_o_e, orient_toPoint2D]; norm_num [orientI]

example : (IPoint.toPoint2D ⟨3, 4⟩) ∉ line[ℝ, IPoint.toPoint2D ⟨0, 0⟩, IPoint.toPoint2D ⟨1, 1⟩] := by
  rw [mem_line_iff_orient ne_o_e, orient_toPoint2D]; norm_num [orientI]

/-- The two diagonals of the square `[0, 2]²` meet exactly at its centre. -/
example (p : Point2D) :
    p ∈ line[ℝ, Point2D.mk 0 0, Point2D.mk 2 2] ∧ p ∈ line[ℝ, Point2D.mk 0 2, Point2D.mk 2 0] ↔
      p = Point2D.mk 1 1 := by
  have h : cross (Point2D.mk 2 2 - Point2D.mk 0 0) (Point2D.mk 2 0 - Point2D.mk 0 2) ≠ 0 := by
    norm_num [cross]
  rw [mem_line_inter_iff h]
  have : lineInter (Point2D.mk 0 0) (Point2D.mk 2 2) (Point2D.mk 0 2) (Point2D.mk 2 0) =
      Point2D.mk 1 1 := by
    ext <;> norm_num [lineInter, cross]
  rw [this]

end ComputationalGeometry.Examples.Line
