import LeanComputationalGeometry.SegmentIntersection

/-!
# Exact segment intersection, worked

Every case of `segInterQ`: a proper crossing at a non-integer point, an endpoint touch, a
collinear overlap, collinear disjoint segments, collinear segments meeting in one point, parallel
segments, a degenerate segment on and off the other, and two equal degenerate segments.
-/

namespace ComputationalGeometry.Examples.SegInter

open ComputationalGeometry

def q (x y : ℚ) : QPoint := ⟨x, y⟩

/-- Crossing at `(3/4, 1/4)`. -/
example : segInterQ (q 0 0) (q 3 1) (q 0 1) (q 1 0) = .point (q (3/4) (1/4)) := by decide +kernel
/-- Touching at an endpoint. -/
example : segInterQ (q 0 0) (q 2 2) (q 2 2) (q 3 0) = .point (q 2 2) := by decide +kernel
/-- Lines cross outside the segments. -/
example : segInterQ (q 0 0) (q 1 0) (q 2 1) (q 2 (-1)) = .empty := by decide +kernel
/-- Collinear overlap `[(1, 1), (2, 2)]`. -/
example : segInterQ (q 0 0) (q 2 2) (q 3 3) (q 1 1) = .overlap (q 1 1) (q 2 2) := by decide +kernel
/-- Collinear, disjoint. -/
example : segInterQ (q 0 0) (q 1 0) (q 2 0) (q 3 0) = .empty := by decide +kernel
/-- Collinear, meeting in one point. -/
example : segInterQ (q 0 0) (q 1 0) (q 1 0) (q 3 0) = .point (q 1 0) := by decide +kernel
/-- Parallel. -/
example : segInterQ (q 0 0) (q 1 0) (q 0 1) (q 1 1) = .empty := by decide +kernel
/-- A degenerate segment on the other one. -/
example : segInterQ (q 1 1) (q 1 1) (q 0 0) (q 2 2) = .point (q 1 1) := by decide +kernel
/-- A degenerate segment off it. -/
example : segInterQ (q 1 0) (q 1 0) (q 0 0) (q 2 2) = .empty := by decide +kernel
/-- Two equal points. -/
example : segInterQ (q 1 0) (q 1 0) (q 1 0) (q 1 0) = .point (q 1 0) := by decide +kernel

/-- The overlap, read as a set of the real plane. -/
example : segment ℝ (q 0 0).toPoint2D (q 2 2).toPoint2D ∩ segment ℝ (q 3 3).toPoint2D (q 1 1).toPoint2D =
    segment ℝ (q 1 1).toPoint2D (q 2 2).toPoint2D := by
  rw [← segInterQ_toSet, show segInterQ (q 0 0) (q 2 2) (q 3 3) (q 1 1) = .overlap (q 1 1) (q 2 2)
    by decide +kernel]
  rfl

end ComputationalGeometry.Examples.SegInter
