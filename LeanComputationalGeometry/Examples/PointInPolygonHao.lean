import LeanComputationalGeometry.PointInPolygonHao

/-!
# Example: a square listed twice

The ring runs around its middle twice. The number of crossings is even, so counting crossings says outside,
while the winding number is `2` and the nonzero rule says inside. The ring is not simple.
-/

namespace ComputationalGeometry.Examples

/-- The square `[0, 2] × [0, 2]`, twice around. -/
def twiceAround : List IPoint :=
  [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]

theorem twiceAround_disagree :
    (⟨1, 1⟩ : IPoint).toPoint2D ∈ (toRawPolygon twiceAround).region ∧
      ¬Odd ((toRawPolygon twiceAround).haoCount (⟨1, 1⟩ : IPoint).toPoint2D) := by
  refine ⟨(region_toRawPolygon _ _).mpr (by decide), ?_⟩
  rw [RawPolygon.odd_haoCount_iff _ (by rw [onBoundary_toRawPolygon]; decide), windingNumber_toRawPolygon]
  decide

end ComputationalGeometry.Examples
