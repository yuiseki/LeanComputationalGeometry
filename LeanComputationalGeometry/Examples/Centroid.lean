import LeanComputationalGeometry.Polygon.Centroid

/-!
# Examples: the centre of mass is not the mean of the vertices

A square with a vertex in the middle of its lower side. The centre of mass is the middle of the square;
the mean of the five vertices lies lower. An extra vertex on a side changes the mean and not the region.
-/

namespace ComputationalGeometry.Examples

open Point2D
open RawPolygon (ofList centreOfMass)

/-- The square with an extra vertex at `(1, 0)`. -/
noncomputable def squareWithExtraVertex : RawPolygon :=
  ofList [mk 0 0, mk 1 0, mk 2 0, mk 2 2, mk 0 2]

theorem sum_edges_square (f : Point2D → Point2D → ℝ) :
    ∑ i, f (squareWithExtraVertex.vertex i)
      (squareWithExtraVertex.vertex (squareWithExtraVertex.next i)) =
      f (mk 0 0) (mk 1 0) + f (mk 1 0) (mk 2 0) + f (mk 2 0) (mk 2 2) + f (mk 2 2) (mk 0 2) +
        f (mk 0 2) (mk 0 0) := by
  change ∑ i : Fin 5, _ = _
  rw [Fin.sum_univ_five]; rfl

theorem centreOfMass_square : squareWithExtraVertex.centreOfMass = mk 1 1 := by
  have h0 := sum_edges_square cross
  have h1 := sum_edges_square fun p q => (p.x + q.x) * cross p q
  have h2 := sum_edges_square fun p q => (p.y + q.y) * cross p q
  change squareWithExtraVertex.signedArea2 = _ at h0
  change squareWithExtraVertex.momentX = _ at h1
  change squareWithExtraVertex.momentY = _ at h2
  rw [centreOfMass, h0, h1, h2]
  norm_num [cross]

/-- The mean of the vertices has height `4 / 5`, not `1`. -/
theorem mean_vertices_square : (∑ i, (squareWithExtraVertex.vertex i).y) / 5 = 4 / 5 := by
  have : ∑ i, (squareWithExtraVertex.vertex i).y = 4 := by
    change ∑ i : Fin 5, _ = _
    rw [Fin.sum_univ_five]
    change (mk 0 0).y + (mk 1 0).y + (mk 2 0).y + (mk 2 2).y + (mk 0 2).y = 4
    norm_num
  rw [this]

end ComputationalGeometry.Examples
