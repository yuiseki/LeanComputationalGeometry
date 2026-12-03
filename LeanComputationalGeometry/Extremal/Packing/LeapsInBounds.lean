import LeanComputationalGeometry.Extremal.Packing.CircleInCircleOptimal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Leaps in Bounds interface compatibility

This module mirrors the public statement definitions at the fixed Leaps in Bounds
snapshot recorded in `docs/research/CIRCLE_IN_CIRCLE_TARGETS.md`. It keeps the
library dependency-free while providing checked bridges from the internal packing
predicate and exact small-`n` theorems.
-/

namespace LeapsInBoundsCompat

open ComputationalGeometry

/-- The plane used by the Leaps in Bounds circle-in-circle statement. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The fixed-snapshot external statement for packing unit disks in a disk. -/
def IsPacking {n : ℕ} (R : ℝ) (c : Fin n → Plane) : Prop :=
  0 ≤ R ∧
  (∀ i, Metric.closedBall (c i) 1 ⊆ Metric.closedBall (0 : Plane) R) ∧
  ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)

/-- The external universal lower-bound statement. -/
def LowerBound (n : ℕ) (a : ℝ) : Prop :=
  ∀ R, ∀ c : Fin n → Plane, IsPacking R c → a ≤ R

/-- The external existential upper-bound statement. -/
def UpperBound (n : ℕ) (a : ℝ) : Prop :=
  ∃ c : Fin n → Plane, IsPacking a c

/-- Fixed-snapshot representation of sums of rational multiples of square roots. -/
noncomputable def radical (terms : List (ℤ × ℕ)) (d : ℕ) : ℝ :=
  (terms.map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / d

/-- External radical lower-bound statement. -/
def RadicalLowerBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound n (radical terms d)

/-- External radical upper-bound statement. -/
def RadicalUpperBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound n (radical terms d)

/-- For a nonempty configuration, the fixed-snapshot packing predicate agrees
with the internal center-coordinate predicate. -/
theorem isPacking_iff_internal {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → Plane} :
    IsPacking R c ↔ ComputationalGeometry.IsCircleInCirclePacking R c := by
  constructor
  · rintro ⟨hR, hcontain, hdisjoint⟩
    exact (ComputationalGeometry.isBallPacking_iff_isCircleInCirclePacking).mp
      ⟨by norm_num, hcontain, hdisjoint⟩
  · intro h
    have hR : 1 ≤ R :=
      ComputationalGeometry.one_le_radius_of_isCircleInCirclePacking hn h
    have hball :=
      (ComputationalGeometry.isBallPacking_iff_isCircleInCirclePacking).mpr h
    exact ⟨by linarith, hball.2.1, hball.2.2⟩

/-! The following adapters expose both sides of each exact small-`n` result in
the plain public `LowerBound` and `UpperBound` forms. -/

theorem lowerBound_one : LowerBound 1 1 := by
  intro R c hc
  have hinternal := (isPacking_iff_internal (n := 1) (by omega)).mp hc
  exact (ComputationalGeometry.exists_circleInCirclePacking_one_iff R).mp
    ⟨c, hinternal⟩

theorem upperBound_one : UpperBound 1 1 := by
  obtain ⟨c, hc⟩ :=
    (ComputationalGeometry.exists_circleInCirclePacking_one_iff 1).mpr le_rfl
  exact ⟨c, (isPacking_iff_internal (n := 1) (by omega)).mpr hc⟩

theorem lowerBound_two : LowerBound 2 2 := by
  intro R c hc
  have hinternal := (isPacking_iff_internal (n := 2) (by omega)).mp hc
  exact (ComputationalGeometry.exists_circleInCirclePacking_two_iff R).mp
    ⟨c, hinternal⟩

theorem upperBound_two : UpperBound 2 2 := by
  obtain ⟨c, hc⟩ :=
    (ComputationalGeometry.exists_circleInCirclePacking_two_iff 2).mpr le_rfl
  exact ⟨c, (isPacking_iff_internal (n := 2) (by omega)).mpr hc⟩

theorem lowerBound_three : LowerBound 3 (1 + 2 / Real.sqrt 3) := by
  intro R c hc
  have hinternal := (isPacking_iff_internal (n := 3) (by omega)).mp hc
  exact (ComputationalGeometry.exists_circleInCirclePacking_three_iff R).mp
    ⟨c, hinternal⟩

theorem upperBound_three : UpperBound 3 (1 + 2 / Real.sqrt 3) := by
  obtain ⟨c, hc⟩ :=
    (ComputationalGeometry.exists_circleInCirclePacking_three_iff
      (1 + 2 / Real.sqrt 3)).mpr le_rfl
  exact ⟨c, (isPacking_iff_internal (n := 3) (by omega)).mpr hc⟩

theorem lowerBound_five : LowerBound 5 (1 + 1 / Real.sin (Real.pi / 5)) := by
  intro R c hc
  have hinternal := (isPacking_iff_internal (n := 5) (by omega)).mp hc
  exact (ComputationalGeometry.exists_circleInCirclePacking_five_iff R).mp
    ⟨c, hinternal⟩

theorem upperBound_five : UpperBound 5 (1 + 1 / Real.sin (Real.pi / 5)) := by
  obtain ⟨c, hc⟩ :=
    (ComputationalGeometry.exists_circleInCirclePacking_five_iff
      (1 + 1 / Real.sin (Real.pi / 5))).mpr le_rfl
  exact ⟨c, (isPacking_iff_internal (n := 5) (by omega)).mpr hc⟩

/-- `n = 4` lower-bound certificate in the fixed Radical syntax. -/
theorem radicalLowerBound_four : RadicalLowerBound 4 [(1, 1), (1, 2)] 1 := by
  intro R c hc
  have hinternal := (isPacking_iff_internal (n := 4) (by omega)).mp hc
  have hR := (ComputationalGeometry.exists_circleInCirclePacking_four_iff R).mp
    ⟨c, hinternal⟩
  simpa [RadicalLowerBound, LowerBound, radical] using hR

/-- `n = 6` lower-bound certificate in the fixed Radical syntax. -/
theorem radicalLowerBound_six : RadicalLowerBound 6 [(3, 1)] 1 := by
  intro R c hc
  have hinternal := (isPacking_iff_internal (n := 6) (by omega)).mp hc
  have hR := (ComputationalGeometry.exists_circleInCirclePacking_six_iff R).mp
    ⟨c, hinternal⟩
  simpa [RadicalLowerBound, LowerBound, radical] using hR

/-- `n = 7` lower-bound certificate in the fixed Radical syntax. -/
theorem radicalLowerBound_seven : RadicalLowerBound 7 [(3, 1)] 1 := by
  intro R c hc
  have hinternal := (isPacking_iff_internal (n := 7) (by omega)).mp hc
  have hR := (ComputationalGeometry.exists_circleInCirclePacking_seven_iff R).mp
    ⟨c, hinternal⟩
  simpa [RadicalLowerBound, LowerBound, radical] using hR

/-- `n = 4` upper-bound witness, exposed in the fixed Radical syntax. -/
theorem radicalUpperBound_four : RadicalUpperBound 4 [(1, 1), (1, 2)] 1 := by
  obtain ⟨c, hc⟩ :=
    (ComputationalGeometry.exists_circleInCirclePacking_four_iff
      (1 + Real.sqrt 2)).mpr le_rfl
  have hcompat : UpperBound 4 (1 + Real.sqrt 2) := by
    refine ⟨c, ?_⟩
    exact (isPacking_iff_internal (n := 4) (by omega)).mpr hc
  simpa [RadicalUpperBound, UpperBound, radical] using hcompat

/-- `n = 6` upper-bound witness, exposed in the fixed Radical syntax. -/
theorem radicalUpperBound_six : RadicalUpperBound 6 [(3, 1)] 1 := by
  obtain ⟨c, hc⟩ :=
    (ComputationalGeometry.exists_circleInCirclePacking_six_iff 3).mpr le_rfl
  have hcompat : UpperBound 6 3 := by
    refine ⟨c, ?_⟩
    exact (isPacking_iff_internal (n := 6) (by omega)).mpr hc
  simpa [RadicalUpperBound, UpperBound, radical] using hcompat

/-- `n = 7` upper-bound witness, exposed in the fixed Radical syntax. -/
theorem radicalUpperBound_seven : RadicalUpperBound 7 [(3, 1)] 1 := by
  obtain ⟨c, hc⟩ :=
    (ComputationalGeometry.exists_circleInCirclePacking_seven_iff 3).mpr le_rfl
  have hcompat : UpperBound 7 3 := by
    refine ⟨c, ?_⟩
    exact (isPacking_iff_internal (n := 7) (by omega)).mpr hc
  simpa [RadicalUpperBound, UpperBound, radical] using hcompat

theorem lowerBound_four : LowerBound 4 (1 + Real.sqrt 2) := by
  simpa [RadicalLowerBound, LowerBound, radical] using radicalLowerBound_four

theorem upperBound_four : UpperBound 4 (1 + Real.sqrt 2) := by
  simpa [RadicalUpperBound, UpperBound, radical] using radicalUpperBound_four

theorem lowerBound_six : LowerBound 6 3 := by
  simpa [RadicalLowerBound, LowerBound, radical] using radicalLowerBound_six

theorem upperBound_six : UpperBound 6 3 := by
  simpa [RadicalUpperBound, UpperBound, radical] using radicalUpperBound_six

theorem lowerBound_seven : LowerBound 7 3 := by
  simpa [RadicalLowerBound, LowerBound, radical] using radicalLowerBound_seven

theorem upperBound_seven : UpperBound 7 3 := by
  simpa [RadicalUpperBound, UpperBound, radical] using radicalUpperBound_seven

end LeapsInBoundsCompat
