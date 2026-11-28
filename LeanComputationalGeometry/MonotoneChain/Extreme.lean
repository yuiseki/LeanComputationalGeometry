import LeanComputationalGeometry.MonotoneChain.Simple
import LeanComputationalGeometry.Polygon.Extreme

/-!
# The monotone chain returns exactly the extreme points

When the input is not contained in a line (`three_le_monotoneChainI_iff`), the vertices of the
hull ring are exactly the extreme points of the convex hull of the input
(`extremePoints_monotoneChainI`): collinear input points on hull edges and interior points are
dropped, and every extreme point is kept. The lower-dimensional cases (empty, one point, a segment)
are covered by `checkHullI_sound` and are not restated here.
-/

namespace ComputationalGeometry

/-- **Hull vertices = extreme points.** -/
theorem extremePoints_monotoneChainI (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length) :
    (convexHull ℝ (ptSet S)).extremePoints ℝ = ptSet (monotoneChainI S) := by
  rw [← (monotoneChainI_correct S).2, ← range_toRawPolygon]
  exact RawPolygon.extremePoints_convexHull (monotoneChainI_strictlyConvex S h3)
    (by rw [toRawPolygon_n]; exact h3)

/-- A point of the input is kept by the monotone chain iff it is an extreme point of the hull. -/
theorem mem_monotoneChainI_iff_extreme (S : List IPoint) (h3 : 3 ≤ (monotoneChainI S).length)
    (p : IPoint) :
    p ∈ monotoneChainI S ↔ p.toPoint2D ∈ (convexHull ℝ (ptSet S)).extremePoints ℝ := by
  rw [extremePoints_monotoneChainI S h3]
  constructor
  · intro h; exact ⟨p, h, rfl⟩
  · rintro ⟨q, hq, e⟩
    rwa [← IPoint.toPoint2D_injective e]

end ComputationalGeometry
