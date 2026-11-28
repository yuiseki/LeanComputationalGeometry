import LeanComputationalGeometry.SegmentDistance
import LeanComputationalGeometry.Circle
import LeanComputationalGeometry.Transform
import LeanComputationalGeometry.Exact

/-!
# Exact rational constructions

Integer inputs give rational constructions: intersection points, projections, circumcenters. This
file adds a computable layer on rational coordinates, `QPoint`, embedded in the one plane
`Point2D` by `QPoint.toPoint2D` (no competing plane), with integer points embedded by
`IPoint.toQ` (`toPoint2D_toQ`). Every construction returns exactly the real construction of
the library on the embedded points:

| Rational | Real | Theorem |
| --- | --- | --- |
| `orientQ`, `dotQ`, `sqDistQ`, `inCircleQ` | `orient`, `dot`, `sqDist`, `inCircle` | `orient_toPoint2D_Q`, … |
| `lineMapQ` | `AffineMap.lineMap` | `lineMap_toPoint2D_Q` |
| `lineInterQ` (`none` for parallel or equal lines) | `lineInter` | `lineInterQ_spec`, `lineInterQ_eq_none_iff` |
| `projLineQ` (`none` for a degenerate line) | `projLine` | `projLineQ_spec` |
| `closestOnSegQ`, `segSqDistQ` | `closestOnSeg`, `segSqDist` | `closestOnSegQ_spec`, `segSqDistQ_spec` |
| `circumcenterQ` (`none` for collinear points) | `circumcenter` | `circumcenterQ_spec` |
| `affineQ` | `linMap` and a translation | `affineQ_toPoint2D`, `orientQ_affineQ` |

The degenerate cases are separated, not hidden: `lineClassQ` tells a unique intersection, parallel
distinct lines and equal lines apart (`lineClassQ_unique`, `lineClassQ_parallel`,
`lineClassQ_same`); a degenerate segment has itself as closest point; collinear triangles have no
circumcenter (`circumcenterQ_eq_none_iff`, and `not_exists_equidistant_of_collinear` says why).
Constructions that need square roots (the distance itself, circle–line intersections) are not
represented: distances are compared through squared distances.
-/

namespace ComputationalGeometry

/-- A point with rational coordinates. -/
structure QPoint where
  x : ℚ
  y : ℚ
  deriving DecidableEq, Repr

namespace QPoint

/-- The point of the plane with these coordinates. -/
noncomputable def toPoint2D (a : QPoint) : Point2D := Point2D.mk a.x a.y

@[simp] theorem x_toPoint2D (a : QPoint) : a.toPoint2D.x = (a.x : ℝ) := rfl
@[simp] theorem y_toPoint2D (a : QPoint) : a.toPoint2D.y = (a.y : ℝ) := rfl

theorem toPoint2D_injective : Function.Injective toPoint2D := by
  intro a b h
  have hx : (a.x : ℝ) = b.x := by simpa using congrArg Point2D.x h
  have hy : (a.y : ℝ) = b.y := by simpa using congrArg Point2D.y h
  cases a; cases b
  simp only [mk.injEq]
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

end QPoint

/-- An integer point as a rational point. -/
def IPoint.toQ (a : IPoint) : QPoint := ⟨a.x, a.y⟩

theorem toPoint2D_toQ (a : IPoint) : a.toQ.toPoint2D = a.toPoint2D := by
  apply Point2D.ext <;> simp [IPoint.toQ]

open Point2D

/-! ## Predicates -/

def orientQ (a b c : QPoint) : ℚ := (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)
def crossQ (u₁ u₂ v₁ v₂ : ℚ) : ℚ := u₁ * v₂ - u₂ * v₁
def dotQ (a b c d : QPoint) : ℚ := (b.x - a.x) * (d.x - c.x) + (b.y - a.y) * (d.y - c.y)
def sqDistQ (a b : QPoint) : ℚ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2

theorem orient_toPoint2D_Q (a b c : QPoint) :
    orient a.toPoint2D b.toPoint2D c.toPoint2D = (orientQ a b c : ℝ) := by
  simp only [orient, cross, orientQ, x_sub, y_sub, QPoint.x_toPoint2D, QPoint.y_toPoint2D]
  push_cast; ring

theorem sqDist_toPoint2D_Q (a b : QPoint) : sqDist a.toPoint2D b.toPoint2D = (sqDistQ a b : ℝ) := by
  simp only [sqDist, sqDistQ, QPoint.x_toPoint2D, QPoint.y_toPoint2D]; push_cast; ring

/-- `dotQ a b c d` is the dot product of `b - a` and `d - c`. -/
theorem dot_toPoint2D_Q (a b c d : QPoint) :
    dot (b.toPoint2D - a.toPoint2D) (d.toPoint2D - c.toPoint2D) = (dotQ a b c d : ℝ) := by
  simp only [dot, dotQ, x_sub, y_sub, QPoint.x_toPoint2D, QPoint.y_toPoint2D]; push_cast; ring

theorem orientQ_toQ (a b c : IPoint) : orientQ a.toQ b.toQ c.toQ = (orientI a b c : ℚ) := by
  simp only [orientQ, orientI, IPoint.toQ]; push_cast; ring

/-- The InCircle determinant on rational points. -/
def inCircleQ (a b c d : QPoint) : ℚ :=
  let adx := a.x - d.x; let ady := a.y - d.y
  let bdx := b.x - d.x; let bdy := b.y - d.y
  let cdx := c.x - d.x; let cdy := c.y - d.y
  (adx ^ 2 + ady ^ 2) * (bdx * cdy - bdy * cdx) - (bdx ^ 2 + bdy ^ 2) * (adx * cdy - ady * cdx) +
    (cdx ^ 2 + cdy ^ 2) * (adx * bdy - ady * bdx)

theorem inCircle_toPoint2D_Q (a b c d : QPoint) :
    inCircle a.toPoint2D b.toPoint2D c.toPoint2D d.toPoint2D = (inCircleQ a b c d : ℝ) := by
  rw [inCircle_eq]
  simp only [inCircleQ, QPoint.x_toPoint2D, QPoint.y_toPoint2D]
  push_cast; ring

/-! ## Points on lines -/

/-- `a + t (b - a)`. -/
def lineMapQ (a b : QPoint) (t : ℚ) : QPoint := ⟨a.x + t * (b.x - a.x), a.y + t * (b.y - a.y)⟩

theorem lineMap_toPoint2D_Q (a b : QPoint) (t : ℚ) :
    (lineMapQ a b t).toPoint2D = AffineMap.lineMap a.toPoint2D b.toPoint2D (t : ℝ) := by
  apply Point2D.ext <;>
    simp [lineMapQ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] <;> ring

/-! ## Intersection of two lines -/

/-- The intersection of the lines `a b` and `c d`; `none` when they are parallel or equal. -/
def lineInterQ (a b c d : QPoint) : Option QPoint :=
  let D := crossQ (b.x - a.x) (b.y - a.y) (d.x - c.x) (d.y - c.y)
  if D = 0 then none
  else some (lineMapQ a b (crossQ (c.x - a.x) (c.y - a.y) (d.x - c.x) (d.y - c.y) / D))

theorem cross_toPoint2D_Q (a b c d : QPoint) :
    cross (b.toPoint2D - a.toPoint2D) (d.toPoint2D - c.toPoint2D) =
      (crossQ (b.x - a.x) (b.y - a.y) (d.x - c.x) (d.y - c.y) : ℝ) := by
  simp only [cross, crossQ, x_sub, y_sub, QPoint.x_toPoint2D, QPoint.y_toPoint2D]; push_cast; ring

theorem lineInterQ_eq_none_iff (a b c d : QPoint) :
    lineInterQ a b c d = none ↔ cross (b.toPoint2D - a.toPoint2D) (d.toPoint2D - c.toPoint2D) = 0 := by
  rw [cross_toPoint2D_Q]
  simp only [lineInterQ]
  split_ifs with h <;> simp [h]

/-- **Exact line intersection.** A returned point is the real intersection of the two lines, which
lie in it and in nothing else. -/
theorem lineInterQ_spec {a b c d x : QPoint} (h : lineInterQ a b c d = some x) :
    x.toPoint2D = lineInter a.toPoint2D b.toPoint2D c.toPoint2D d.toPoint2D ∧
      ∀ p, p ∈ line[ℝ, a.toPoint2D, b.toPoint2D] ∧ p ∈ line[ℝ, c.toPoint2D, d.toPoint2D] ↔
        p = x.toPoint2D := by
  simp only [lineInterQ] at h
  split_ifs at h with hD
  cases h
  have hD' : cross (b.toPoint2D - a.toPoint2D) (d.toPoint2D - c.toPoint2D) ≠ 0 := by
    rw [cross_toPoint2D_Q]; exact_mod_cast hD
  have hx : (lineMapQ a b (crossQ (c.x - a.x) (c.y - a.y) (d.x - c.x) (d.y - c.y) /
      crossQ (b.x - a.x) (b.y - a.y) (d.x - c.x) (d.y - c.y))).toPoint2D =
      lineInter a.toPoint2D b.toPoint2D c.toPoint2D d.toPoint2D := by
    rw [lineMap_toPoint2D_Q, lineInter, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    congr 2
    rw [cross_toPoint2D_Q a c c d, cross_toPoint2D_Q a b c d]; push_cast; rfl
  refine ⟨hx, fun p => ?_⟩
  rw [hx]; exact mem_line_inter_iff hD'

/-! ## Classifying two lines -/

/-- How two lines meet. -/
inductive LineClass
  | unique (p : QPoint)
  | parallel
  | same
  deriving DecidableEq, Repr

/-- Classify the lines `a b` and `c d` (both nondegenerate): one common point, none, or equal. -/
def lineClassQ (a b c d : QPoint) : LineClass :=
  match lineInterQ a b c d with
  | some p => .unique p
  | none => if orientQ a b c = 0 then .same else .parallel

theorem lineClassQ_unique {a b c d p : QPoint} (h : lineClassQ a b c d = .unique p) :
    ∀ q, q ∈ line[ℝ, a.toPoint2D, b.toPoint2D] ∧ q ∈ line[ℝ, c.toPoint2D, d.toPoint2D] ↔
      q = p.toPoint2D := by
  unfold lineClassQ at h
  split at h
  · next p' hp => cases h; exact (lineInterQ_spec hp).2
  · split_ifs at h

/-- Parallel distinct lines have no common point. -/
theorem lineClassQ_parallel {a b c d : QPoint} (hab : a ≠ b) (hcd : c ≠ d)
    (h : lineClassQ a b c d = .parallel) :
    ∀ q, ¬ (q ∈ line[ℝ, a.toPoint2D, b.toPoint2D] ∧ q ∈ line[ℝ, c.toPoint2D, d.toPoint2D]) := by
  unfold lineClassQ at h
  split at h
  · cases h
  · next hn =>
    split_ifs at h with hc
    have hab' : a.toPoint2D ≠ b.toPoint2D := fun e => hab (QPoint.toPoint2D_injective e)
    have hcd' : c.toPoint2D ≠ d.toPoint2D := fun e => hcd (QPoint.toPoint2D_injective e)
    have hpar := (lineInterQ_eq_none_iff a b c d).mp hn
    rintro q ⟨h1, h2⟩
    rw [mem_line_iff_orient hab'] at h1
    rw [mem_line_iff_orient hcd'] at h2
    apply hc
    have : orient a.toPoint2D b.toPoint2D c.toPoint2D = 0 := by
      have hdne : d.toPoint2D - c.toPoint2D ≠ 0 := sub_ne_zero.mpr hcd'.symm
      simp only [orient, cross, x_sub, y_sub] at h1 h2 hpar ⊢
      by_cases hx : d.toPoint2D.x - c.toPoint2D.x = 0
      · have hy : d.toPoint2D.y - c.toPoint2D.y ≠ 0 := by
          intro hy; apply hdne; apply Point2D.ext <;> simp only [x_sub, y_sub, x_zero, y_zero] <;>
            linarith
        have e : (d.toPoint2D.y - c.toPoint2D.y) *
            ((b.toPoint2D.x - a.toPoint2D.x) * (q.y - c.toPoint2D.y) -
              (b.toPoint2D.y - a.toPoint2D.y) * (q.x - c.toPoint2D.x)) = 0 := by
          linear_combination (b.toPoint2D.y - a.toPoint2D.y) * h2 +
            (q.y - c.toPoint2D.y) * hpar + 0 * hx
        have e2 := (mul_eq_zero.mp e).resolve_left hy
        linear_combination h1 - e2
      · have e : (d.toPoint2D.x - c.toPoint2D.x) *
            ((b.toPoint2D.x - a.toPoint2D.x) * (q.y - c.toPoint2D.y) -
              (b.toPoint2D.y - a.toPoint2D.y) * (q.x - c.toPoint2D.x)) = 0 := by
          linear_combination (b.toPoint2D.x - a.toPoint2D.x) * h2 +
            (q.x - c.toPoint2D.x) * hpar
        have e2 := (mul_eq_zero.mp e).resolve_left hx
        linear_combination h1 - e2
    rw [orient_toPoint2D_Q] at this; exact_mod_cast this

/-- Equal lines: every point of one is on the other. -/
theorem lineClassQ_same {a b c d : QPoint} (hab : a ≠ b) (hcd : c ≠ d)
    (h : lineClassQ a b c d = .same) :
    ∀ q, q ∈ line[ℝ, a.toPoint2D, b.toPoint2D] → q ∈ line[ℝ, c.toPoint2D, d.toPoint2D] := by
  unfold lineClassQ at h
  split at h
  · cases h
  · next hn =>
    split_ifs at h with hc
    have hab' : a.toPoint2D ≠ b.toPoint2D := fun e => hab (QPoint.toPoint2D_injective e)
    have hcd' : c.toPoint2D ≠ d.toPoint2D := fun e => hcd (QPoint.toPoint2D_injective e)
    have hpar := (lineInterQ_eq_none_iff a b c d).mp hn
    have hc' : orient a.toPoint2D b.toPoint2D c.toPoint2D = 0 := by
      rw [orient_toPoint2D_Q]; exact_mod_cast hc
    intro q hq
    rw [mem_line_iff_orient hab'] at hq
    rw [mem_line_iff_orient hcd']
    have hbne : b.toPoint2D - a.toPoint2D ≠ 0 := sub_ne_zero.mpr hab'.symm
    simp only [orient, cross, x_sub, y_sub] at hq hpar hc' ⊢
    -- `c` and `q` are on the line `a b`, and `d - c` is parallel to it
    by_cases hx : b.toPoint2D.x - a.toPoint2D.x = 0
    · have hy : b.toPoint2D.y - a.toPoint2D.y ≠ 0 := by
        intro hy; apply hbne; apply Point2D.ext <;> simp only [x_sub, y_sub, x_zero, y_zero] <;>
          linarith
      have e : (b.toPoint2D.y - a.toPoint2D.y) *
          ((d.toPoint2D.x - c.toPoint2D.x) * (q.y - c.toPoint2D.y) -
            (d.toPoint2D.y - c.toPoint2D.y) * (q.x - c.toPoint2D.x)) = 0 := by
        linear_combination (d.toPoint2D.y - c.toPoint2D.y) * (hq - hc') -
          (q.y - c.toPoint2D.y) * hpar + 0 * hx
      exact (mul_eq_zero.mp e).resolve_left hy
    · have e : (b.toPoint2D.x - a.toPoint2D.x) *
          ((d.toPoint2D.x - c.toPoint2D.x) * (q.y - c.toPoint2D.y) -
            (d.toPoint2D.y - c.toPoint2D.y) * (q.x - c.toPoint2D.x)) = 0 := by
        linear_combination (d.toPoint2D.x - c.toPoint2D.x) * (hq - hc') -
          (q.x - c.toPoint2D.x) * hpar
      exact (mul_eq_zero.mp e).resolve_left hx

/-! ## Projection and closest points -/

/-- The projection of `p` onto the line `a b`; `none` when `a = b`. -/
def projLineQ (a b p : QPoint) : Option QPoint :=
  if a = b then none else some (lineMapQ a b (dotQ a p a b / sqDistQ b a))

theorem projParam_toPoint2D_Q (a b p : QPoint) :
    projParam a.toPoint2D b.toPoint2D p.toPoint2D = ((dotQ a p a b / sqDistQ b a : ℚ) : ℝ) := by
  rw [projParam, dot_toPoint2D_Q, sqDist_toPoint2D_Q]; push_cast; rfl

theorem projLineQ_spec {a b p x : QPoint} (h : projLineQ a b p = some x) :
    x.toPoint2D = projLine a.toPoint2D b.toPoint2D p.toPoint2D := by
  simp only [projLineQ] at h
  split_ifs at h
  cases h
  rw [lineMap_toPoint2D_Q, projLine, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  congr 2
  have := projParam_toPoint2D_Q a b p
  rw [projParam] at this
  exact this.symm

/-- `t` clamped to `[0, 1]`, exactly. -/
def clamp01Q (t : ℚ) : ℚ := max 0 (min 1 t)

theorem clamp01_cast (t : ℚ) : clamp01 (t : ℝ) = ((clamp01Q t : ℚ) : ℝ) := by
  simp [clamp01, clamp01Q]

/-- The point of the segment `a b` closest to `p` (`a` for a degenerate segment). -/
def closestOnSegQ (a b p : QPoint) : QPoint :=
  if a = b then a else lineMapQ a b (clamp01Q (dotQ a p a b / sqDistQ b a))

/-- The squared distance from `p` to the segment `a b`. -/
def segSqDistQ (a b p : QPoint) : ℚ := sqDistQ p (closestOnSegQ a b p)

theorem closestOnSegQ_spec (a b p : QPoint) :
    (closestOnSegQ a b p).toPoint2D = closestOnSeg a.toPoint2D b.toPoint2D p.toPoint2D := by
  unfold closestOnSegQ closestOnSeg
  split_ifs with hab
  · subst hab; simp
  · rw [lineMap_toPoint2D_Q, projParam_toPoint2D_Q, clamp01_cast]

theorem segSqDistQ_spec (a b p : QPoint) :
    (segSqDistQ a b p : ℝ) = segSqDist a.toPoint2D b.toPoint2D p.toPoint2D := by
  rw [segSqDistQ, segSqDist, ← closestOnSegQ_spec, sqDist_toPoint2D_Q]

/-- **Exact point–segment distance.** The squared distance from `p` to the segment is attained at
`closestOnSegQ` and is least. -/
theorem segSqDistQ_isLeast (a b p : QPoint) :
    IsLeast ((fun q => sqDist p.toPoint2D q) '' segment ℝ a.toPoint2D b.toPoint2D)
      (segSqDistQ a b p : ℝ) := by
  rw [segSqDistQ_spec]; exact isLeast_segSqDist _ _ _

/-! ## Circumcenters -/

/-- The circumcenter of `a b c`; `none` for collinear points. -/
def circumcenterQ (a b c : QPoint) : Option QPoint :=
  let D := 2 * orientQ a b c
  if orientQ a b c = 0 then none
  else some ⟨a.x + (sqDistQ b a * (c.y - a.y) - sqDistQ c a * (b.y - a.y)) / D,
    a.y + (sqDistQ c a * (b.x - a.x) - sqDistQ b a * (c.x - a.x)) / D⟩

theorem circumcenterQ_eq_none_iff (a b c : QPoint) :
    circumcenterQ a b c = none ↔ orient a.toPoint2D b.toPoint2D c.toPoint2D = 0 := by
  rw [orient_toPoint2D_Q]; simp only [circumcenterQ]
  split_ifs with h <;> simp [h]

theorem circumcenterQ_spec {a b c u : QPoint} (h : circumcenterQ a b c = some u) :
    u.toPoint2D = circumcenter a.toPoint2D b.toPoint2D c.toPoint2D ∧
      sqDist b.toPoint2D u.toPoint2D = sqDist a.toPoint2D u.toPoint2D ∧
      sqDist c.toPoint2D u.toPoint2D = sqDist a.toPoint2D u.toPoint2D := by
  simp only [circumcenterQ] at h
  split_ifs at h with h0
  cases h
  have ho : orient a.toPoint2D b.toPoint2D c.toPoint2D ≠ 0 := by
    rw [orient_toPoint2D_Q]; exact_mod_cast h0
  have hu : (QPoint.toPoint2D ⟨a.x + (sqDistQ b a * (c.y - a.y) - sqDistQ c a * (b.y - a.y)) /
      (2 * orientQ a b c), a.y + (sqDistQ c a * (b.x - a.x) - sqDistQ b a * (c.x - a.x)) /
      (2 * orientQ a b c)⟩) = circumcenter a.toPoint2D b.toPoint2D c.toPoint2D := by
    apply Point2D.ext <;>
      simp only [circumcenter, QPoint.x_toPoint2D, QPoint.y_toPoint2D, x_mk, y_mk,
        orient_toPoint2D_Q, sqDist_toPoint2D_Q] <;> push_cast <;> ring
  refine ⟨hu, ?_, ?_⟩
  · rw [hu]; exact sqDist_circumcenter_b ho
  · rw [hu]; exact sqDist_circumcenter_c ho

/-! ## Rational affine maps -/

/-- The affine map `p ↦ [[m₁₁, m₁₂], [m₂₁, m₂₂]] p + (t₁, t₂)`. -/
def affineQ (m₁₁ m₁₂ m₂₁ m₂₂ t₁ t₂ : ℚ) (p : QPoint) : QPoint :=
  ⟨m₁₁ * p.x + m₁₂ * p.y + t₁, m₂₁ * p.x + m₂₂ * p.y + t₂⟩

theorem affineQ_toPoint2D (m₁₁ m₁₂ m₂₁ m₂₂ t₁ t₂ : ℚ) (p : QPoint) :
    (affineQ m₁₁ m₁₂ m₂₁ m₂₂ t₁ t₂ p).toPoint2D =
      linMap m₁₁ m₁₂ m₂₁ m₂₂ p.toPoint2D + Point2D.mk t₁ t₂ := by
  apply Point2D.ext <;> simp [affineQ, linMap]

/-- A rational affine map multiplies orientations by its determinant. -/
theorem orientQ_affineQ (m₁₁ m₁₂ m₂₁ m₂₂ t₁ t₂ : ℚ) (a b c : QPoint) :
    orientQ (affineQ m₁₁ m₁₂ m₂₁ m₂₂ t₁ t₂ a) (affineQ m₁₁ m₁₂ m₂₁ m₂₂ t₁ t₂ b)
      (affineQ m₁₁ m₁₂ m₂₁ m₂₂ t₁ t₂ c) = (m₁₁ * m₂₂ - m₁₂ * m₂₁) * orientQ a b c := by
  simp only [orientQ, affineQ]; ring

end ComputationalGeometry
