import LeanComputationalGeometry.Exact
import LeanComputationalGeometry.Triangle
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The no-three-in-line problem

Points of the `n × n` integer grid, no three on a line. The collinearity test
is the integer orientation `orientI` of `Exact.lean`, which agrees with the
real orientation of the points (`orient_toPoint2D`), so it is the collinearity
of the real points (`collinear_iff_orientI`).

- `NoThreeInLine.subset`: a subset of a valid set is valid.
- `NoThreeInLine.card_le`: at most `2n` points, since each row holds at most
  two (three points of a row are on a line).
- `NoThreeInLine.image_symm`: a map of the grid that preserves collinearity
  (such as the eight symmetries of the square) maps valid sets to valid sets,
  so a search may fix a symmetry class. Finding no solution invariant under
  a symmetry says nothing about solutions without it.
-/

namespace ComputationalGeometry

open Finset

/-- Three grid points are on a line. -/
def GridCollinear (p q r : IPoint) : Prop := orientI p q r = 0

/-- Grid collinearity is collinearity of the real points. -/
theorem collinear_iff_orientI (p q r : IPoint) :
    Collinear ℝ ({p.toPoint2D, q.toPoint2D, r.toPoint2D} : Set Point2D) ↔ GridCollinear p q r := by
  have := (Triangle.nondegenerate_iff_not_collinear (⟨p.toPoint2D, q.toPoint2D, r.toPoint2D⟩ :
    Triangle))
  simp only [Triangle.Nondegenerate, Triangle.signedArea2, orient_toPoint2D, ne_eq,
    Int.cast_eq_zero] at this
  unfold GridCollinear
  tauto

/-- No three distinct points of `s` are on a line. -/
def NoThreeInLine (s : Finset IPoint) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p ≠ q → p ≠ r → q ≠ r → ¬ GridCollinear p q r

/-- All points in the `n × n` grid `{0, …, n - 1}²`. -/
def InGrid (n : ℕ) (s : Finset IPoint) : Prop :=
  ∀ p ∈ s, 0 ≤ p.x ∧ p.x < n ∧ 0 ≤ p.y ∧ p.y < n

theorem NoThreeInLine.subset {s t : Finset IPoint} (h : NoThreeInLine t) (hst : s ⊆ t) :
    NoThreeInLine s :=
  fun p hp q hq r hr => h p (hst hp) q (hst hq) r (hst hr)

/-- Three points of one row are on a line. -/
theorem gridCollinear_of_row {p q r : IPoint} (hq : q.y = p.y) (hr : r.y = p.y) :
    GridCollinear p q r := by
  simp [GridCollinear, orientI, hq, hr]

/-- **At most `2n` points.** -/
theorem NoThreeInLine.card_le {n : ℕ} {s : Finset IPoint} (hg : InGrid n s) (h : NoThreeInLine s) :
    s.card ≤ 2 * n := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p : IPoint => p.y.toNat) (t := range n)
    (fun p hp => by
      obtain ⟨-, -, h0, h1⟩ := hg p hp
      simp only [coe_range, Set.mem_Iio]; omega)]
  calc ∑ c ∈ range n, (s.filter fun p => p.y.toNat = c).card
      ≤ ∑ _c ∈ range n, 2 := by
        refine sum_le_sum fun c _ => ?_
        by_contra hc
        obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp (not_le.mp hc)
        simp only [mem_filter] at hp hq hr
        have yp := (hg p hp.1).2.2.1
        have yq := (hg q hq.1).2.2.1
        have yr := (hg r hr.1).2.2.1
        exact h p hp.1 q hq.1 r hr.1 hpq hpr hqr
          (gridCollinear_of_row (by omega) (by omega))
    _ = 2 * n := by simp [mul_comm]

/-- A map preserving collinearity of grid points maps valid sets to valid sets. -/
theorem NoThreeInLine.image_symm {s : Finset IPoint} (h : NoThreeInLine s) (g : IPoint → IPoint)
    (hcol : ∀ p q r, GridCollinear (g p) (g q) (g r) → GridCollinear p q r) :
    NoThreeInLine (s.image g) := by
  intro p hp q hq r hr hpq hpr hqr hc
  obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
  obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
  obtain ⟨r', hr', rfl⟩ := mem_image.mp hr
  exact h p' hp' q' hq' r' hr' (fun e => hpq (by rw [e])) (fun e => hpr (by rw [e]))
    (fun e => hqr (by rw [e])) (hcol _ _ _ hc)

/-- The quarter turn of the `n × n` grid, `(x, y) ↦ (n - 1 - y, x)`, preserves
collinearity. -/
theorem gridCollinear_rot (n : ℤ) (p q r : IPoint)
    (h : GridCollinear ⟨n - 1 - p.y, p.x⟩ ⟨n - 1 - q.y, q.x⟩ ⟨n - 1 - r.y, r.x⟩) :
    GridCollinear p q r := by
  simp only [GridCollinear, orientI] at *
  linarith

end ComputationalGeometry
