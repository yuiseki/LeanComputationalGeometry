import LeanComputationalGeometry.GreedyStab

/-!
# Greedy interval stabbing, worked

Five intervals need two points; the greedy choice finds `3` and `8`, meets every interval, and no
set of points meeting them all is smaller (a single point cannot).
-/

namespace ComputationalGeometry.Examples.GreedyStab

open ComputationalGeometry

/-- `[1, 3]`, `[2, 5]`, `[6, 8]`, `[0, 4]`, `[7, 9]`, as `⟨left, right⟩`. -/
def ivs : List IPoint := [⟨1, 3⟩, ⟨2, 5⟩, ⟨6, 8⟩, ⟨0, 4⟩, ⟨7, 9⟩]

example : greedyStab ivs = [3, 8] := by decide +kernel

example : ∀ I ∈ ivs, ∃ x ∈ greedyStab ivs, InIv x I :=
  greedyStab_stabs ivs (by decide)

/-- Every stabbing set has at least two points. -/
example (Q : Finset ℤ) (hQ : ∀ I ∈ ivs, ∃ x ∈ Q, InIv x I) : 2 ≤ Q.card := by
  have := greedyStab_optimal ivs Q hQ
  have h : (greedyStab ivs).length = 2 := by decide +kernel
  omega

example : greedyStab [] = [] := by decide +kernel

end ComputationalGeometry.Examples.GreedyStab
