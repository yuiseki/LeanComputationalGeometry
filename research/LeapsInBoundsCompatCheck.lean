import LeapsInBounds.Statements.CircleInCircle

/-!
Compatibility check for the fixed external snapshot
`a6ae5665c5c18bafae09da57a4693987a29082e7`.

Run this file from the external `formal/` project at Lean/Mathlib v4.36.0 with:
`lake env lean /path/to/LeanComputationalGeometry/research/LeapsInBoundsCompatCheck.lean`.
The local mirrors below are intentionally written in the external statement's syntax; the `rfl`
examples ensure every copied statement definition still matches the pinned public constants.
-/

namespace LeapsInBoundsCompatCheck

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsPacking {n : ℕ} (R : ℝ) (c : Fin n → Plane) : Prop :=
  0 ≤ R ∧
  (∀ i, Metric.closedBall (c i) 1 ⊆ Metric.closedBall (0 : Plane) R) ∧
  ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)

def LowerBound (n : ℕ) (a : ℝ) : Prop :=
  ∀ R, ∀ c : Fin n → Plane, IsPacking R c → a ≤ R

def UpperBound (n : ℕ) (a : ℝ) : Prop :=
  ∃ c : Fin n → Plane, IsPacking a c

noncomputable def radical (terms : List (ℤ × ℕ)) (d : ℕ) : ℝ :=
  (terms.map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / d

def RadicalLowerBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound n (radical terms d)

def RadicalUpperBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound n (radical terms d)

example {n : ℕ} : @LeapsInBounds.CircleInCircle.IsPacking n = @IsPacking n := rfl
example : LeapsInBounds.CircleInCircle.LowerBound = LowerBound := rfl
example : LeapsInBounds.CircleInCircle.UpperBound = UpperBound := rfl
example : LeapsInBounds.radical = radical := rfl
example : LeapsInBounds.CircleInCircle.RadicalLowerBound = RadicalLowerBound := rfl
example : LeapsInBounds.CircleInCircle.RadicalUpperBound = RadicalUpperBound := rfl

end LeapsInBoundsCompatCheck
