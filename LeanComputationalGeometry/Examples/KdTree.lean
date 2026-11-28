import LeanComputationalGeometry.KdTree

/-!
# k-d tree range reporting, worked

Eight points; rectangles with points inside, on the boundary, none inside, an empty rectangle and
a degenerate (segment) rectangle; duplicates are reported twice.
-/

namespace ComputationalGeometry.Examples.KdTree

open ComputationalGeometry ComputationalGeometry.KdTree

def pts : List IPoint := [⟨3, 1⟩, ⟨0, 3⟩, ⟨5, 4⟩, ⟨2, 2⟩, ⟨4, 0⟩, ⟨1, 5⟩, ⟨-1, 1⟩, ⟨3, 3⟩]

example : (build pts).rangeQuery ⟨1, 3, 1, 3⟩ = [⟨3, 1⟩, ⟨2, 2⟩, ⟨3, 3⟩] := by decide +kernel
example : (build pts).rangeQuery ⟨10, 20, 0, 5⟩ = [] := by decide +kernel
/-- An empty rectangle. -/
example : (build pts).rangeQuery ⟨3, 1, 0, 5⟩ = [] := by decide +kernel
/-- A degenerate rectangle: the vertical segment `x = 3`. -/
example : (build pts).rangeQuery ⟨3, 3, 0, 5⟩ = [⟨3, 1⟩, ⟨3, 3⟩] := by decide +kernel
example : (build [⟨1, 1⟩, ⟨1, 1⟩]).rangeQuery ⟨0, 2, 0, 2⟩ = [⟨1, 1⟩, ⟨1, 1⟩] := by decide +kernel

example (q : IPoint) : q ∈ (build pts).rangeQuery ⟨1, 3, 1, 3⟩ ↔ q ∈ pts ∧ IRect.Mem ⟨1, 3, 1, 3⟩ q :=
  mem_rangeQuery_build pts _ q

end ComputationalGeometry.Examples.KdTree
