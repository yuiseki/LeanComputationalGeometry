import LeanComputationalGeometry.ExactCircle

/-!
# Circles and InCircle, worked

On the unit circle through `(1, 0)`, `(0, 1)`, `(-1, 0)` (counterclockwise):

- the exact determinant is positive at the centre, zero at `(0, -1)`, negative at `(2, 0)`, and
  the theorems turn those signs into statements about Mathlib's sphere of radius `1` about the
  origin;
- the clockwise order flips the sign;
- three collinear points lie on no circle;
- distances are compared exactly through `sqDistI`;
- a projection onto a line, and its minimality.
-/

namespace ComputationalGeometry.Examples.Circle

open ComputationalGeometry

def e₁ : IPoint := ⟨1, 0⟩
def e₂ : IPoint := ⟨0, 1⟩
def e₃ : IPoint := ⟨-1, 0⟩
def o : IPoint := ⟨0, 0⟩

example : orientI e₁ e₂ e₃ = 2 := by decide
example : inCircleI e₁ e₂ e₃ o = 2 := by decide
example : inCircleI e₁ e₂ e₃ ⟨0, -1⟩ = 0 := by decide
example : inCircleI e₁ e₂ e₃ ⟨2, 0⟩ = -6 := by decide
/-- The clockwise order flips the sign. -/
example : inCircleI e₃ e₂ e₁ o = -2 := by decide

/-- The unit circle about the origin, as a Mathlib sphere. -/
noncomputable def unit : EuclideanGeometry.Sphere Point2D := ⟨o.toPoint2D, 1⟩

theorem dist_o_eq (p : IPoint) : dist p.toPoint2D o.toPoint2D = Real.sqrt (sqDistI p o) := by
  rw [dist_eq_sqrt_sqDist, sqDist_toPoint2D]

theorem mem_unit_of (p : IPoint) (h : sqDistI p o = 1) : p.toPoint2D ∈ unit := by
  rw [EuclideanGeometry.mem_sphere]
  show dist p.toPoint2D o.toPoint2D = 1
  rw [dist_o_eq, h]
  simp

theorem e₁_mem : e₁.toPoint2D ∈ unit := mem_unit_of _ (by decide)
theorem e₂_mem : e₂.toPoint2D ∈ unit := mem_unit_of _ (by decide)
theorem e₃_mem : e₃.toPoint2D ∈ unit := mem_unit_of _ (by decide)

/-- The origin is strictly inside the unit circle, read off the sign of the determinant. -/
example : dist o.toPoint2D unit.center < unit.radius :=
  (inCircleI_pos_iff (by decide) e₁_mem e₂_mem e₃_mem o).mp (by decide)

/-- `(0, -1)` is on it. -/
example : (IPoint.toPoint2D ⟨0, -1⟩) ∈ unit :=
  (inCircleI_eq_zero_iff (by decide) e₁_mem e₂_mem e₃_mem _).mp (by decide)

/-- `(2, 0)` is outside. -/
example : unit.radius < dist (IPoint.toPoint2D ⟨2, 0⟩) unit.center :=
  (inCircleI_neg_iff (by decide) e₁_mem e₂_mem e₃_mem _).mp (by decide)

/-- Degenerate input: `(0, 0)`, `(1, 0)`, `(2, 0)` are collinear and lie on no circle. -/
example : ¬ ∃ p : Point2D, sqDist (IPoint.toPoint2D ⟨1, 0⟩) p = sqDist o.toPoint2D p ∧
    sqDist (IPoint.toPoint2D ⟨2, 0⟩) p = sqDist o.toPoint2D p := by
  apply not_exists_equidistant_of_collinear
  · rw [orient_toPoint2D]; norm_num [orientI, o]
  all_goals
    intro h
    have := congrArg Point2D.x h
    norm_num [o] at this

/-- Exact distance comparison: `(3, 4)` is farther from the origin than `(4, 2)`. -/
example : dist (IPoint.toPoint2D ⟨4, 2⟩) o.toPoint2D < dist (IPoint.toPoint2D ⟨3, 4⟩) o.toPoint2D :=
  (dist_lt_dist_iff_sqDistI _ _ _ _).mpr (by decide)

/-- Projection onto the `x`-axis drops `(1, 3)` to `(1, 0)`, which is the closest point of the
axis. -/
example : projLine (Point2D.mk 0 0) (Point2D.mk 2 0) (Point2D.mk 1 3) = Point2D.mk 1 0 := by
  ext <;> norm_num [projLine, dot, sqDist]

example (q : Point2D) (hq : q ∈ line[ℝ, Point2D.mk 0 0, Point2D.mk 2 0]) :
    dist (Point2D.mk 1 3) (projLine (Point2D.mk 0 0) (Point2D.mk 2 0) (Point2D.mk 1 3)) ≤
      dist (Point2D.mk 1 3) q := by
  refine dist_projLine_le ?_ _ hq
  intro h
  have := congrArg Point2D.x h
  norm_num at this

end ComputationalGeometry.Examples.Circle
