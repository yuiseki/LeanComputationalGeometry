import LeanComputationalGeometry.IntervalTree

/-!
# Interval tree stabbing, worked

Five intervals; the tree reports exactly those containing the query point, including endpoint
contact, and nothing for a point outside all of them.
-/

namespace ComputationalGeometry.Examples.IntervalTree

open ComputationalGeometry ComputationalGeometry.IvTree

def ivs : List IPoint := [⟨1, 3⟩, ⟨2, 5⟩, ⟨6, 8⟩, ⟨0, 4⟩, ⟨7, 9⟩]

example : (build ivs).query 3 = [⟨1, 3⟩, ⟨0, 4⟩, ⟨2, 5⟩] := by decide +kernel
example : (build ivs).query 8 = [⟨6, 8⟩, ⟨7, 9⟩] := by decide +kernel
example : (build ivs).query 10 = [] := by decide +kernel

/-- The report is exactly the input intervals containing the point. -/
example (J : IPoint) : J ∈ (build ivs).query 3 ↔ J ∈ ivs ∧ InIv 3 J :=
  mem_query_build ivs (by decide) 3 J

end ComputationalGeometry.Examples.IntervalTree
