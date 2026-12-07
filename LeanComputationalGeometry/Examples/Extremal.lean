import LeanComputationalGeometry.Extremal
import LeanComputationalGeometry.Extremal.Area
import LeanComputationalGeometry.Extremal.Heilbronn
import LeanComputationalGeometry.Extremal.HeilbronnCubic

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

/-! ## Area as measure -/

namespace ComputationalGeometry.Examples.ExtremalArea

open ComputationalGeometry MeasureTheory

/-- The triangle `(0,0), (2,0), (0,3)` has Lebesgue measure 3. -/
example : volume (⟨0, Point2D.mk 2 0, Point2D.mk 0 3⟩ : Triangle).toSet = 3 := by
  rw [volume_toSet]
  simp [Triangle.signedArea2, orient_def]

/-- A degenerate triangle has measure 0. -/
example : volume (⟨0, Point2D.mk 1 1, Point2D.mk 2 2⟩ : Triangle).toSet = 0 := by
  rw [volume_toSet]
  simp [Triangle.signedArea2, orient_def]

end ComputationalGeometry.Examples.ExtremalArea

/-! ## Heilbronn bounds from the fan -/

namespace ComputationalGeometry.Examples.HeilbronnFan

open ComputationalGeometry Heilbronn

/-- `H(4) ≤ 1/2`, from `H(n) ≤ 1/(n - 2)`. -/
example : UpperBound unitSquare 4 (1 / 2) := by
  simpa using square_upperBound (n := 4) (by norm_num)

/-- `Δ(5) ≤ 1/3` (as a fraction of the triangle's area). -/
example : UpperBound unitTriangle 5 ((1 / 3) / 2) := by
  simpa using triangle_upperBound (n := 5) (by norm_num)

end ComputationalGeometry.Examples.HeilbronnFan

/-! ## Heilbronn bounds from the cubic `32 / h³` convex-hull bound -/

namespace ComputationalGeometry.Examples.HeilbronnCubic

open ComputationalGeometry Heilbronn

/-- `H(9) ≤ 1/10`, from the `32 / h³` ear bound and hull triangulation count. -/
example : UpperBound unitSquare 9 ((1 : ℕ) / (10 : ℕ) : ℝ) :=
  square_upper_cubic_9

/-- `H(27) ≤ 32/1331`. -/
example : UpperBound unitSquare 27 ((32 : ℕ) / (1331 : ℕ) : ℝ) :=
  square_upper_cubic_27

/-- `H(27) ≤ 32/1331` in Leaps in Bounds' `SquareRadicalUpperBound` form. -/
example : SquareRadicalUpperBound 27 [(32, 1)] 1331 :=
  square_radical_upper_cubic_27

end ComputationalGeometry.Examples.HeilbronnCubic
