import LeanComputationalGeometry.Segment

/-!
# Exact integer coordinates

The tests of this library are propositions over `ℝ`, so lean-rs cannot compile them. This file adds a
computable layer on `ℤ` coordinates and relates it to the real one through the cast
`IPoint.toPoint2D`:

* `orientI` is `orient` (`orient_toPoint2D`);
* `crossTestI`, `intersectTestI` are `CrossTest`, `IntersectTest`, and decide `ProperlyIntersect` and
  `Intersects` (`crossTestI_iff`, `intersectTestI_iff`, `properlyIntersect_iff_crossTestI`,
  `intersects_iff_intersectTestI`);
* `onSegI` decides membership of a point in a closed segment (`onSegI_iff`).

`IPoint` is input data for computation; the plane stays Mathlib's `EuclideanSpace ℝ (Fin 2)`, and
`toPoint2D` is the only link. All arithmetic is exact (`Int`), so there is no floating point.
-/

namespace ComputationalGeometry

/-- A point with integer coordinates. -/
structure IPoint where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- A segment with integer endpoints. -/
structure ISegment where
  p : IPoint
  q : IPoint
  deriving DecidableEq, Repr

namespace IPoint

/-- The point of the plane with these coordinates. -/
noncomputable def toPoint2D (a : IPoint) : Point2D := Point2D.mk a.x a.y

@[simp] theorem x_toPoint2D (a : IPoint) : a.toPoint2D.x = (a.x : ℝ) := rfl
@[simp] theorem y_toPoint2D (a : IPoint) : a.toPoint2D.y = (a.y : ℝ) := rfl

end IPoint

namespace ISegment

/-- The segment of the plane with these endpoints. -/
noncomputable def toSegment (s : ISegment) : Segment := ⟨s.p.toPoint2D, s.q.toPoint2D⟩

end ISegment

/-- Twice the signed area of the triangle `a b c`, exactly. -/
def orientI (a b c : IPoint) : Int := (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

theorem orient_toPoint2D (a b c : IPoint) :
    orient a.toPoint2D b.toPoint2D c.toPoint2D = (orientI a b c : ℝ) := by
  simp only [orient, cross, orientI, Point2D.x_sub, Point2D.y_sub, IPoint.x_toPoint2D,
    IPoint.y_toPoint2D]
  push_cast
  ring

/-- `t`'s endpoints lie strictly on opposite sides of `s`'s line. -/
def straddlesI (s t : ISegment) : Bool :=
  decide (orientI s.p s.q t.p * orientI s.p s.q t.q < 0)

/-- The strict orientation test. -/
def crossTestI (s t : ISegment) : Bool := straddlesI s t && straddlesI t s

/-- `c` lies between `a` and `b`. -/
def betweenI (a b c : Int) : Bool := decide ((a ≤ c ∧ c ≤ b) ∨ (b ≤ c ∧ c ≤ a))

/-- `x` is on the closed segment `s`. -/
def onSegI (s : ISegment) (x : IPoint) : Bool :=
  decide (orientI s.p s.q x = 0) && betweenI s.p.x s.q.x x.x && betweenI s.p.y s.q.y x.y

/-- The classical segment intersection test. -/
def intersectTestI (s t : ISegment) : Bool :=
  crossTestI s t || onSegI s t.p || onSegI s t.q || onSegI t s.p || onSegI t s.q

theorem straddlesI_iff (s t : ISegment) :
    Straddles s.toSegment t.toSegment ↔ straddlesI s t = true := by
  simp only [Straddles, straddlesI, decide_eq_true_eq, ISegment.toSegment, orient_toPoint2D]
  norm_cast

theorem crossTestI_iff (s t : ISegment) :
    CrossTest s.toSegment t.toSegment ↔ crossTestI s t = true := by
  simp only [CrossTest, crossTestI, Bool.and_eq_true, straddlesI_iff]

theorem betweenI_iff (a b c : Int) :
    (c : ℝ) ∈ Set.uIcc (a : ℝ) (b : ℝ) ↔ betweenI a b c = true := by
  simp only [betweenI, decide_eq_true_eq, Set.mem_uIcc]
  norm_cast

theorem onSegI_iff (s : ISegment) (x : IPoint) :
    x.toPoint2D ∈ s.toSegment.toSet ↔ onSegI s x = true := by
  rw [mem_toSet_iff]
  simp only [onSegI, Bool.and_eq_true, decide_eq_true_eq, ISegment.toSegment,
    orient_toPoint2D, IPoint.x_toPoint2D, IPoint.y_toPoint2D, betweenI_iff]
  norm_cast
  tauto

theorem intersectTestI_iff (s t : ISegment) :
    IntersectTest s.toSegment t.toSegment ↔ intersectTestI s t = true := by
  have hp : s.toSegment.p = s.p.toPoint2D := rfl
  have hq : s.toSegment.q = s.q.toPoint2D := rfl
  have hp' : t.toSegment.p = t.p.toPoint2D := rfl
  have hq' : t.toSegment.q = t.q.toPoint2D := rfl
  simp only [IntersectTest, intersectTestI, Bool.or_eq_true, hp, hq, hp', hq', crossTestI_iff,
    onSegI_iff]
  tauto

/-- The integer test decides whether the closed segments share a point. -/
theorem intersects_iff_intersectTestI (s t : ISegment) :
    Intersects s.toSegment t.toSegment ↔ intersectTestI s t = true := by
  rw [intersects_iff_intersectTest, intersectTestI_iff]

/-- The integer strict test decides proper intersection. -/
theorem properlyIntersect_iff_crossTestI (s t : ISegment) :
    ProperlyIntersect s.toSegment t.toSegment ↔ crossTestI s t = true := by
  rw [properlyIntersect_iff_crossTest, crossTestI_iff]

end ComputationalGeometry
