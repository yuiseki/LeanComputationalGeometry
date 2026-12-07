import LeapsInBounds.Statements.Heilbronn

/-!
Compatibility check for `LeapsInBounds.Statements.Heilbronn` and `Radical`
against the exact definitions mirrored in `LeanComputationalGeometry.Extremal.Heilbronn`
and `LeanComputationalGeometry.Extremal.HeilbronnCubic`.

Run this file from the `leaps-in-bounds/formal` project with:
`lake env lean /path/to/LeanComputationalGeometry/research/LeapsHeilbronnCompatCheck.lean`.
-/

namespace LeapsHeilbronnCompatCheck

abbrev Point2D := EuclideanSpace ℝ (Fin 2)

noncomputable def heilbronnArea (p q r : Point2D) : ℝ :=
  |(q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)| / 2

def unitSquare : Set Point2D := {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

def IsSpread {n : ℕ} (K : Set Point2D) (a : ℝ) (x : Fin n → Point2D) : Prop :=
  (∀ i, x i ∈ K) ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → a ≤ heilbronnArea (x i) (x j) (x k)

def UpperBound (K : Set Point2D) (n : ℕ) (a : ℝ) : Prop :=
  ∀ b, ∀ x : Fin n → Point2D, IsSpread K b x → b ≤ a

noncomputable def radical (terms : List (ℤ × ℕ)) (d : ℕ) : ℝ :=
  (terms.map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / d

def SquareRadicalUpperBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound unitSquare n (radical terms d)

example : LeapsInBounds.Heilbronn.Plane = Point2D := rfl
example : LeapsInBounds.Heilbronn.area = heilbronnArea := rfl
example : LeapsInBounds.Heilbronn.unitSquare = unitSquare := rfl
example {n : ℕ} : @LeapsInBounds.Heilbronn.IsSpread n = @IsSpread n := rfl
example : LeapsInBounds.Heilbronn.UpperBound = UpperBound := rfl
example : LeapsInBounds.radical = radical := rfl
example : LeapsInBounds.Heilbronn.SquareRadicalUpperBound = SquareRadicalUpperBound := rfl

end LeapsHeilbronnCompatCheck
