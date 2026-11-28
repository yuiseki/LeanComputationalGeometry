import LeanComputationalGeometry.ExactRational

/-!
# Exact rational constructions, worked

- the diagonals of the square `[0, 2]²` meet at `(1, 1)`; lines through `(0, 0), (3, 1)` and
  `(0, 1), (1, 0)` meet at the non-integer point `(3/4, 1/4)`;
- parallel distinct lines and equal lines are classified as such;
- projection onto a line, the closest point of a segment (interior, an end, a degenerate segment)
  and the point–segment squared distance;
- the circumcenter of a right triangle, and none for collinear points;
- a rational affine map scales orientations by its determinant.
-/

namespace ComputationalGeometry.Examples.Rational

open ComputationalGeometry

def q (x y : ℚ) : QPoint := ⟨x, y⟩

example : lineInterQ (q 0 0) (q 2 2) (q 0 2) (q 2 0) = some (q 1 1) := by decide +kernel
example : lineInterQ (q 0 0) (q 3 1) (q 0 1) (q 1 0) = some (q (3/4) (1/4)) := by decide +kernel

/-- The real lines meet exactly at `(3/4, 1/4)`. -/
example (p : Point2D) : p ∈ line[ℝ, (q 0 0).toPoint2D, (q 3 1).toPoint2D] ∧
    p ∈ line[ℝ, (q 0 1).toPoint2D, (q 1 0).toPoint2D] ↔ p = (q (3/4) (1/4)).toPoint2D :=
  (lineInterQ_spec (by decide +kernel)).2 p

example : lineClassQ (q 0 0) (q 1 1) (q 0 1) (q 2 3) = .parallel := by decide +kernel
example : lineClassQ (q 0 0) (q 1 1) (q 2 2) (q 5 5) = .same := by decide +kernel

/-- Parallel distinct lines share no point. -/
example (p : Point2D) : ¬ (p ∈ line[ℝ, (q 0 0).toPoint2D, (q 1 1).toPoint2D] ∧
    p ∈ line[ℝ, (q 0 1).toPoint2D, (q 2 3).toPoint2D]) :=
  lineClassQ_parallel (by decide +kernel) (by decide +kernel) (by decide +kernel) p

example : projLineQ (q 0 0) (q 4 0) (q 1 3) = some (q 1 0) := by decide +kernel
example : projLineQ (q 1 1) (q 1 1) (q 1 3) = none := by decide +kernel

example : closestOnSegQ (q 0 0) (q 4 0) (q 1 3) = q 1 0 := by decide +kernel
/-- Beyond the end: the end itself. -/
example : closestOnSegQ (q 0 0) (q 4 0) (q 6 3) = q 4 0 := by decide +kernel
/-- A degenerate segment. -/
example : closestOnSegQ (q 2 2) (q 2 2) (q 6 3) = q 2 2 := by decide +kernel
example : segSqDistQ (q 0 0) (q 4 0) (q 6 3) = 13 := by decide +kernel

example : circumcenterQ (q 0 0) (q 2 0) (q 0 2) = some (q 1 1) := by decide +kernel
example : circumcenterQ (q 0 0) (q 1 1) (q 3 3) = none := by decide +kernel
example : inCircleQ (q 0 0) (q 2 0) (q 0 2) (q 1 1) = 8 := by decide +kernel

example : orientQ (affineQ 2 1 0 3 5 (-1) (q 0 0)) (affineQ 2 1 0 3 5 (-1) (q 1 0))
    (affineQ 2 1 0 3 5 (-1) (q 0 1)) = 6 * orientQ (q 0 0) (q 1 0) (q 0 1) := by decide +kernel

end ComputationalGeometry.Examples.Rational
