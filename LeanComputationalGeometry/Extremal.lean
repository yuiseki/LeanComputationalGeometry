import LeanComputationalGeometry.Exact

/-!
# Extremal problems on the orientation predicate

Bridges from this library's orientation predicate to the statements that
[Leaps in Bounds](https://leapsinbounds.org) uses for the Heilbronn triangle
problem and the rectilinear crossing number, whose proofs live in that
project's `formal/` tree (it pins its own Lean and Mathlib, so it can't import
this library; its formulas are restated here verbatim).

- `heilbronnArea`: the area in `LeapsInBounds.Heilbronn.area`, written with
  coordinates `p 0`, `p 1`. `heilbronnArea_eq_orient`: it is `|orient p q r| / 2`.
- `heilbronnArea_toPoint2D`: for integer points it is `|orientI a b c| / 2`,
  so a configuration with rational coordinates (cleared to integers) has its
  least area computed exactly by `orientI`.
- `heilbronnArea_perm₁₂`, `heilbronnArea_perm₂₃`: independent of the order of
  the vertices, from `orient_swap₁₂` and `orient_swap₂₃`.
- Crossings: `LeapsInBounds.RectilinearCrossing` counts pairs of disjoint
  edges whose closed segments meet. For vertices in general position no
  vertex lies on another edge, so meeting is proper crossing, which
  `properlyIntersect_iff_crossTestI` here decides from integer orientations;
  Leaps in Bounds' `Proofs/RectilinearCrossingCheck.lean` proves the same
  criterion against its own statement.
-/

namespace ComputationalGeometry

/-- The area of the triangle `p q r` as Leaps in Bounds states it. -/
noncomputable def heilbronnArea (p q r : Point2D) : ℝ :=
  |(q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)| / 2

theorem heilbronnArea_eq_orient (p q r : Point2D) :
    heilbronnArea p q r = |orient p q r| / 2 := by
  simp only [heilbronnArea, orient, cross, Point2D.x_sub, Point2D.y_sub]
  simp only [Point2D.x, Point2D.y]
  congr 2
  ring

theorem heilbronnArea_toPoint2D (a b c : IPoint) :
    heilbronnArea a.toPoint2D b.toPoint2D c.toPoint2D = |(orientI a b c : ℝ)| / 2 := by
  rw [heilbronnArea_eq_orient, orient_toPoint2D]

theorem heilbronnArea_perm₁₂ (p q r : Point2D) : heilbronnArea q p r = heilbronnArea p q r := by
  rw [heilbronnArea_eq_orient, heilbronnArea_eq_orient, orient_swap₁₂, abs_neg]

theorem heilbronnArea_perm₂₃ (p q r : Point2D) : heilbronnArea p r q = heilbronnArea p q r := by
  rw [heilbronnArea_eq_orient, heilbronnArea_eq_orient, orient_swap₂₃, abs_neg]

end ComputationalGeometry
