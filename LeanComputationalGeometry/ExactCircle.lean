import LeanComputationalGeometry.Exact
import LeanComputationalGeometry.Circle

/-!
# Exact distances and the exact InCircle test

Integer counterparts of `Distance.lean` and `Circle.lean`, related to the real definitions through
`IPoint.toPoint2D`:

* `dotI`, `sqDistI` are `dot`, `sqDist` on cast points (`dot_toPoint2D`, `sqDist_toPoint2D`), so
  comparing distances of integer points is comparing integers (`dist_lt_dist_iff_sqDistI`);
* `inCircleI` is the InCircle determinant (`inCircle_toPoint2D`), and for a counterclockwise
  integer triangle its sign decides whether `d` is inside, on or outside every circle through the
  three vertices (`inCircleI_pos_iff`, `inCircleI_eq_zero_iff`, `inCircleI_neg_iff`).

No square roots or divisions are taken: the circumcenter is never computed.
-/

namespace ComputationalGeometry

/-- The dot product of two integer vectors. -/
def dotI (u w : IPoint) : Int := u.x * w.x + u.y * w.y

/-- The squared distance between two integer points. -/
def sqDistI (a b : IPoint) : Int := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2

theorem dot_toPoint2D (u w : IPoint) : dot u.toPoint2D w.toPoint2D = (dotI u w : ℝ) := by
  simp only [dot, dotI, IPoint.x_toPoint2D, IPoint.y_toPoint2D]; push_cast; ring

theorem sqDist_toPoint2D (a b : IPoint) : sqDist a.toPoint2D b.toPoint2D = (sqDistI a b : ℝ) := by
  simp only [sqDist, sqDistI, IPoint.x_toPoint2D, IPoint.y_toPoint2D]; push_cast; ring

/-- Comparing distances between integer points is comparing integers. -/
theorem dist_lt_dist_iff_sqDistI (a b c d : IPoint) :
    dist a.toPoint2D b.toPoint2D < dist c.toPoint2D d.toPoint2D ↔ sqDistI a b < sqDistI c d := by
  rw [dist_lt_dist_iff_sqDist, sqDist_toPoint2D, sqDist_toPoint2D]; exact_mod_cast Iff.rfl

theorem dist_le_dist_iff_sqDistI (a b c d : IPoint) :
    dist a.toPoint2D b.toPoint2D ≤ dist c.toPoint2D d.toPoint2D ↔ sqDistI a b ≤ sqDistI c d := by
  rw [dist_le_dist_iff_sqDist, sqDist_toPoint2D, sqDist_toPoint2D]; exact_mod_cast Iff.rfl

/-- The InCircle determinant on integer points, expanded. -/
def inCircleI (a b c d : IPoint) : Int :=
  let adx := a.x - d.x; let ady := a.y - d.y
  let bdx := b.x - d.x; let bdy := b.y - d.y
  let cdx := c.x - d.x; let cdy := c.y - d.y
  let ad := adx ^ 2 + ady ^ 2; let bd := bdx ^ 2 + bdy ^ 2; let cd := cdx ^ 2 + cdy ^ 2
  adx * (bdy * cd - bd * cdy) - ady * (bdx * cd - bd * cdx) + ad * (bdx * cdy - bdy * cdx)

theorem inCircle_toPoint2D (a b c d : IPoint) :
    inCircle a.toPoint2D b.toPoint2D c.toPoint2D d.toPoint2D = (inCircleI a b c d : ℝ) := by
  rw [inCircle_eq]
  simp only [inCircleI, IPoint.x_toPoint2D, IPoint.y_toPoint2D]
  push_cast
  ring

/-- **Exact InCircle.** For a counterclockwise integer triangle `a b c` and any circle through its
vertices, `inCircleI a b c d > 0` exactly when `d` is strictly inside that circle. -/
theorem inCircleI_pos_iff {a b c : IPoint} (h : 0 < orientI a b c)
    {s : EuclideanGeometry.Sphere Point2D} (ha : a.toPoint2D ∈ s) (hb : b.toPoint2D ∈ s)
    (hc : c.toPoint2D ∈ s) (d : IPoint) :
    0 < inCircleI a b c d ↔ dist d.toPoint2D s.center < s.radius := by
  have h' : 0 < orient a.toPoint2D b.toPoint2D c.toPoint2D := by
    rw [orient_toPoint2D]; exact_mod_cast h
  rw [← inCircle_pos_iff_sphere h' ha hb hc, inCircle_toPoint2D]
  exact_mod_cast Iff.rfl

theorem inCircleI_eq_zero_iff {a b c : IPoint} (h : orientI a b c ≠ 0)
    {s : EuclideanGeometry.Sphere Point2D} (ha : a.toPoint2D ∈ s) (hb : b.toPoint2D ∈ s)
    (hc : c.toPoint2D ∈ s) (d : IPoint) :
    inCircleI a b c d = 0 ↔ d.toPoint2D ∈ s := by
  have h' : orient a.toPoint2D b.toPoint2D c.toPoint2D ≠ 0 := by
    rw [orient_toPoint2D]; exact_mod_cast h
  rw [← inCircle_eq_zero_iff_sphere h' ha hb hc, inCircle_toPoint2D]
  exact_mod_cast Iff.rfl

theorem inCircleI_neg_iff {a b c : IPoint} (h : 0 < orientI a b c)
    {s : EuclideanGeometry.Sphere Point2D} (ha : a.toPoint2D ∈ s) (hb : b.toPoint2D ∈ s)
    (hc : c.toPoint2D ∈ s) (d : IPoint) :
    inCircleI a b c d < 0 ↔ s.radius < dist d.toPoint2D s.center := by
  have h' : 0 < orient a.toPoint2D b.toPoint2D c.toPoint2D := by
    rw [orient_toPoint2D]; exact_mod_cast h
  rw [← inCircle_neg_iff_sphere h' ha hb hc, inCircle_toPoint2D]
  exact_mod_cast Iff.rfl

end ComputationalGeometry
