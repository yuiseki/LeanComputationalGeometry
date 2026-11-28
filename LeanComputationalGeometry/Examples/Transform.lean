import LeanComputationalGeometry.Transform
import LeanComputationalGeometry.ExactHull

/-!
# Transformations, duality and the sorting reduction, worked

- a shear (determinant `1`) keeps an orientation, a reflection flips it, a scaling by `2`
  multiplies it by `4`;
- the point `(2, 4)` and the line `y = x + 1`: the point is above the line, and the dual of the
  line is above the dual of the point;
- the lifts of `0 < 1 < 2` turn left; the lifted points of `-2, -1, 0, 1, 3`, given to the exact
  hull algorithm in scrambled order, come back in sorted order: all five are hull vertices.
-/

namespace ComputationalGeometry.Examples.Transform

open ComputationalGeometry

example (p q r : Point2D) :
    orient (linMap 1 1 0 1 p) (linMap 1 1 0 1 q) (linMap 1 1 0 1 r) = orient p q r := by
  rw [orient_linMap]; ring

example (p q r : Point2D) :
    orient (linMap 2 0 0 2 p) (linMap 2 0 0 2 q) (linMap 2 0 0 2 r) = 4 * orient p q r := by
  rw [orient_linMap]; ring

example : 0 < aboveBy (1, 1) (Point2D.mk 2 4) := by norm_num [aboveBy]
example : 0 < aboveBy (dualLine (Point2D.mk 2 4)) (dualPoint (1, 1)) :=
  (dual_above_iff _ _).mp (by norm_num [aboveBy])

example : 0 < orient (lift 0) (lift 1) (lift 2) := orient_lift_pos (by norm_num) (by norm_num)

/-- The integer lifts of `-2, -1, 0, 1, 3`, scrambled. -/
def lifted : List IPoint := [⟨1, 1⟩, ⟨-2, 4⟩, ⟨3, 9⟩, ⟨0, 0⟩, ⟨-1, 1⟩]

/-- The hull lists them sorted by `x`: the convex hull sorts. -/
example : convexHullI lifted = some [⟨-2, 4⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨3, 9⟩] := by decide +kernel

end ComputationalGeometry.Examples.Transform
