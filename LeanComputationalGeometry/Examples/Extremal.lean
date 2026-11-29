import LeanComputationalGeometry.Extremal

/-!
# Extremal problems: the Heilbronn area through `orientI`

The area of Leaps in Bounds' Heilbronn statement, computed exactly for
integer points: the unit right triangle has area `1/2`, and in Goldberg's
11-point configuration for `H(11) ≥ 1/27` (coordinates times 18) the triangle
on its first three points has `orientI = 24`, so area `24 / 2 = 12` on the
scaled grid and `12 / 18² = 1/27` in the unit square, one of its smallest.
-/

namespace ComputationalGeometry.Examples.Extremal

open ComputationalGeometry

example : heilbronnArea (IPoint.toPoint2D ⟨0, 0⟩) (IPoint.toPoint2D ⟨1, 0⟩)
    (IPoint.toPoint2D ⟨0, 1⟩) = 1 / 2 := by
  rw [heilbronnArea_toPoint2D, show orientI ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ = 1 by decide]
  norm_num

example : orientI ⟨6, 0⟩ ⟨12, 0⟩ ⟨0, 4⟩ = 24 := by decide

example : heilbronnArea (IPoint.toPoint2D ⟨6, 0⟩) (IPoint.toPoint2D ⟨12, 0⟩)
    (IPoint.toPoint2D ⟨0, 4⟩) = 12 := by
  rw [heilbronnArea_toPoint2D, show orientI ⟨6, 0⟩ ⟨12, 0⟩ ⟨0, 4⟩ = 24 by decide]
  norm_num

end ComputationalGeometry.Examples.Extremal
