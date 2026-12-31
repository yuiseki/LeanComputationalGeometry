import LeanComputationalGeometry.RingAssembly

/-!
# Examples: joining edges at a point where four of them meet

Two triangles `0 → 1 → 2 → 0` and `0 → 3 → 4 → 0` that touch at the corner `0`: two edges arrive there and
two depart, so the edges can be joined. An open path cannot.
-/

namespace ComputationalGeometry.Examples

open Finset

/-- The six edges start at these corners, -/
def touchSrc : Fin 6 → Fin 5 := ![0, 1, 2, 0, 3, 4]

/-- and end at these. -/
def touchTgt : Fin 6 → Fin 5 := ![1, 2, 0, 3, 4, 0]

theorem touching_triangles : ∃ σ : Equiv.Perm (Fin 6), ∀ e, touchSrc (σ e) = touchTgt e :=
  exists_next_edge (by decide)

/-- The path `0 → 1 → 2` cannot be closed. -/
theorem open_path : ¬∃ σ : Equiv.Perm (Fin 2), ∀ e, (![0, 1] : Fin 2 → Fin 3) (σ e) = ![1, 2] e :=
  fun ⟨σ, h⟩ => absurd (card_eq_of_next_edge σ h 0) (by decide)

end ComputationalGeometry.Examples
