import LeanComputationalGeometry.Perturbation

/-!
# Simulation of Simplicity, worked

Three collinear points `(0, 0)`, `(1, 1)`, `(2, 2)` have orientation `0`; perturbed symbolically
with indices `0, 1, 2` they get a definite sign, which flips when two points swap. A nondegenerate
triple keeps its sign. Equal points are perturbed apart too.
-/

namespace ComputationalGeometry.Examples.Perturbation

open ComputationalGeometry

example : orientI ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 2⟩ = 0 := by decide
example : orientSoS ⟨0, 0⟩ 0 ⟨1, 1⟩ 1 ⟨2, 2⟩ 2 = 1 := by decide
example : orientSoS ⟨1, 1⟩ 1 ⟨0, 0⟩ 0 ⟨2, 2⟩ 2 = -1 := by decide
/-- Three copies of one point. -/
example : orientSoS ⟨5, 5⟩ 0 ⟨5, 5⟩ 1 ⟨5, 5⟩ 2 = 1 := by decide
/-- A nondegenerate triple keeps its sign. -/
example : orientSoS ⟨0, 0⟩ 7 ⟨0, 1⟩ 3 ⟨1, 0⟩ 5 = -1 := by decide

/-- The symbolic answer is the sign for all small perturbations. -/
example : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
    (0 < orient (pert ⟨0, 0⟩ 0 ε) (pert ⟨1, 1⟩ 1 ε) (pert ⟨2, 2⟩ 2 ε) ↔
      orientSoS ⟨0, 0⟩ 0 ⟨1, 1⟩ 1 ⟨2, 2⟩ 2 = 1) ∧
    (orient (pert ⟨0, 0⟩ 0 ε) (pert ⟨1, 1⟩ 1 ε) (pert ⟨2, 2⟩ 2 ε) < 0 ↔
      orientSoS ⟨0, 0⟩ 0 ⟨1, 1⟩ 1 ⟨2, 2⟩ 2 = -1) :=
  orientSoS_spec _ _ _ (by decide) (by decide) (by decide)

end ComputationalGeometry.Examples.Perturbation
