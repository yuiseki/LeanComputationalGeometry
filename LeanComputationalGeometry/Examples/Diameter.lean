import LeanComputationalGeometry.ExactDiameter

/-!
# Diameters, worked

The farthest pair of eight scattered points, by brute force and through the hull, and Mathlib's
diameter of the set; one point and no points have diameter `0`; duplicates do not matter.
-/

namespace ComputationalGeometry.Examples.Diameter

open ComputationalGeometry

def pts : List IPoint := [⟨3, 1⟩, ⟨0, 3⟩, ⟨5, 4⟩, ⟨2, 2⟩, ⟨4, 0⟩, ⟨1, 5⟩, ⟨-1, 1⟩, ⟨3, 3⟩]

example : farthestPairI pts = some (⟨5, 4⟩, ⟨-1, 1⟩) := by decide
example : diameterViaHullI pts = some (⟨-1, 1⟩, ⟨5, 4⟩) := by decide +kernel

example : Metric.diam (ptSet pts) = dist (IPoint.toPoint2D ⟨5, 4⟩) (IPoint.toPoint2D ⟨-1, 1⟩) :=
  diam_ptSet_eq (by decide)

example : Metric.diam (ptSet [⟨2, 2⟩]) = 0 := diam_ptSet_eq_zero (by decide)
example : Metric.diam (ptSet []) = 0 := diam_ptSet_eq_zero (by decide)
example : farthestPairI [⟨1, 1⟩, ⟨1, 1⟩] = some (⟨1, 1⟩, ⟨1, 1⟩) := by decide

end ComputationalGeometry.Examples.Diameter
