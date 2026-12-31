import LeanComputationalGeometry.Polygon.CentroidHoles

/-!
# Example: a square with a hole near one side

The square `[0, 10] × [0, 10]` without `[6, 8] × [1, 3]`. The centre of mass moves away from the hole, to
`(59 / 12, 41 / 8)`.
-/

namespace ComputationalGeometry.Examples

open Point2D
open RawPolygon (ofList)

/-- The outer ring counterclockwise, the hole clockwise. -/
noncomputable def squareWithHole : PolygonWithHoles :=
  ⟨ofList [mk 0 0, mk 10 0, mk 10 10, mk 0 10], [ofList [mk 6 1, mk 6 3, mk 8 3, mk 8 1]]⟩

theorem sum_edges_four (a b c d : Point2D) (f : Point2D → Point2D → ℝ) :
    ∑ i, f ((ofList [a, b, c, d]).vertex i) ((ofList [a, b, c, d]).vertex ((ofList [a, b, c, d]).next i)) =
      f a b + f b c + f c d + f d a := by
  change ∑ i : Fin 4, _ = _
  rw [Fin.sum_univ_four]; rfl

theorem centreOfMass_squareWithHole : squareWithHole.centreOfMass = mk (59 / 12) (41 / 8) := by
  have h0 := fun a b c d => sum_edges_four a b c d cross
  have h1 := fun a b c d => sum_edges_four a b c d fun p q => (p.x + q.x) * cross p q
  have h2 := fun a b c d => sum_edges_four a b c d fun p q => (p.y + q.y) * cross p q
  change ∀ a b c d, (ofList [a, b, c, d]).signedArea2 = _ at h0
  change ∀ a b c d, (ofList [a, b, c, d]).momentX = _ at h1
  change ∀ a b c d, (ofList [a, b, c, d]).momentY = _ at h2
  simp only [PolygonWithHoles.centreOfMass, PolygonWithHoles.signedArea2, PolygonWithHoles.allRings,
    squareWithHole, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2]
  norm_num [cross]

end ComputationalGeometry.Examples
