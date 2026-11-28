import Mathlib.GroupTheory.Perm.Cycle.Type
import LeanComputationalGeometry.Exact

/-!
# Doubly connected edge lists

The combinatorial layer of a planar subdivision: `E` half-edges and `V` vertices, each half-edge
with an origin, a twin (the same edge traversed the other way) and the next and previous
half-edges around its face.

* `DCEL.Valid`: twin is a fixed-point-free involution, `next` and `prev` are inverse, and the
  destination of a half-edge (the origin of its twin) is the origin of the next one.
* `checkDCEL` decides validity (`checkDCEL_iff`), so DCELs produced by external code (e.g. GEOS or a
  triangulator) can be checked.
* Consequences: half-edges come in twin pairs, so `E` is even (`even_card`); `next` is a
  permutation (`nextPerm`); faces are its cycles; the previous half-edge ends where `e` starts
  (`origin_twin_prev`).
* `IDCEL` attaches integer coordinates to the vertices, and `faceTurnsLeftI` checks that every
  half-edge turns left or goes straight into its successor at the shared vertex.

Not formalised: that a valid DCEL with coordinates is a planar embedding (no crossing edges, faces
as regions), Euler's formula, and the construction of a DCEL from a set of segments (overlay).
-/

namespace ComputationalGeometry

/-- A doubly connected edge list with `V` vertices and `E` half-edges. -/
structure DCEL (V E : ℕ) where
  origin : Fin E → Fin V
  twin : Fin E → Fin E
  next : Fin E → Fin E
  prev : Fin E → Fin E
  deriving DecidableEq

namespace DCEL

variable {V E : ℕ} (D : DCEL V E)

/-- The vertex a half-edge points to. -/
def dest (e : Fin E) : Fin V := D.origin (D.twin e)

/-- The DCEL axioms. -/
structure Valid : Prop where
  twin_twin : ∀ e, D.twin (D.twin e) = e
  twin_ne : ∀ e, D.twin e ≠ e
  next_prev : ∀ e, D.next (D.prev e) = e
  prev_next : ∀ e, D.prev (D.next e) = e
  origin_next : ∀ e, D.origin (D.next e) = D.dest e

instance : Decidable D.Valid :=
  decidable_of_iff ((∀ e, D.twin (D.twin e) = e) ∧ (∀ e, D.twin e ≠ e) ∧
      (∀ e, D.next (D.prev e) = e) ∧ (∀ e, D.prev (D.next e) = e) ∧
      (∀ e, D.origin (D.next e) = D.dest e))
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- The validity checker. -/
def checkDCEL : Bool := decide D.Valid

theorem checkDCEL_iff : D.checkDCEL = true ↔ D.Valid := by simp [checkDCEL]

variable {D}

/-- `next` as a permutation; faces are its cycles. -/
def nextPerm (h : D.Valid) : Equiv.Perm (Fin E) :=
  ⟨D.next, D.prev, h.prev_next, h.next_prev⟩

theorem origin_twin_prev (h : D.Valid) (e : Fin E) : D.origin (D.twin (D.prev e)) = D.origin e := by
  have := h.origin_next (D.prev e)
  rw [h.next_prev] at this
  exact this.symm

/-- **Half-edges come in pairs.** -/
theorem even_card (h : D.Valid) : Even E := by
  let f : Function.End (Fin E) := D.twin
  have hf : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, sq]; funext e; exact h.twin_twin e
  have := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := f)
    (hp := ⟨Nat.prime_two⟩) hf
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨e, he⟩ => h.twin_ne e he⟩
  rw [Fintype.card_fin, h0] at this
  exact Nat.even_iff.mpr this

end DCEL

/-- A DCEL with integer vertex coordinates. -/
structure IDCEL (V E : ℕ) extends DCEL V E where
  pos : Fin V → IPoint

namespace IDCEL

variable {V E : ℕ} (D : IDCEL V E)

/-- Every half-edge turns left or goes straight into its successor. -/
def faceTurnsLeftI : Bool :=
  decide (∀ e : Fin E, 0 ≤ orientI (D.pos (D.origin e)) (D.pos (D.dest e))
    (D.pos (D.toDCEL.dest (D.next e))))

end IDCEL

end ComputationalGeometry
