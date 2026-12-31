import LeanComputationalGeometry.ArrangementWinding
import LeanComputationalGeometry.Polygon.Bounded

/-!
# Example: two squares with a common side

The squares `[0, 2] × [0, 2]` and `[2, 4] × [0, 2]` share the side `x = 2`. No general position is needed:
rings exist for their union, their difference and even for their intersection, which is only that side.
Around the points inside the union the rings wind once, on either side of the common side.
-/

namespace ComputationalGeometry.Examples

open Classical in
/-- Rings for the union, the difference and the intersection of any two domains. -/
theorem overlay_rings (D D' : IDomain) :
    ∀ e ∈ [RegionExpr.union (.domain D) (.domain D'), .diff (.domain D) (.domain D'),
      .inter (.domain D) (.domain D')], ∃ Ps : List RawPolygon, ∀ p ∉ e.onEdges,
        (Ps.map fun P => P.windingNumber p).sum = if p ∈ e.toSet then 1 else 0 := by
  have h := RegionExpr.isBounded_domain D
  have h' := RegionExpr.isBounded_domain D'
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact RegionExpr.exists_rings _ (RegionExpr.isBounded_union h h')
  · exact RegionExpr.exists_rings _ (RegionExpr.isBounded_diff h)
  · exact RegionExpr.exists_rings _ (RegionExpr.isBounded_inter h)

/-- The union of the two squares. -/
def neighbours : RegionExpr := .union (.domain [⟨[⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩], []⟩])
  (.domain [⟨[⟨2, 0⟩, ⟨4, 0⟩, ⟨4, 2⟩, ⟨2, 2⟩], []⟩])

/-- Points on either side of the common side, and on it, belong to the union. -/
example : neighbours.memI ⟨1, 1⟩ = true ∧ neighbours.memI ⟨3, 1⟩ = true ∧
    neighbours.memI ⟨2, 1⟩ = true ∧ neighbours.memI ⟨5, 1⟩ = false := by decide

end ComputationalGeometry.Examples
