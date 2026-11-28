import LeanComputationalGeometry.Search
import Mathlib.Tactic.IntervalCases

/-!
# One-dimensional searching, worked

Binary search and range counting on the sorted sequence `1, 3, 3, 5, 8, 13, 21, 21`:

- the first position not below `3`, `4`, `0` and `100`;
- range counts, including an empty range and a range of repeated keys;
- the comparison count, against the bound `⌊log₂ 8⌋ + 1 = 4`;
- the range count theorem applied to the sequence.
-/

namespace ComputationalGeometry.Examples.Search

open ComputationalGeometry

def keys : List ℤ := [1, 3, 3, 5, 8, 13, 21, 21]

def a (i : ℕ) : ℤ := keys.getD i 0

example : lowerBound a 3 0 8 = 1 := by decide +kernel
example : lowerBound a 4 0 8 = 3 := by decide +kernel
example : lowerBound a 0 0 8 = 0 := by decide +kernel
example : lowerBound a 100 0 8 = 8 := by decide +kernel

theorem rangeCount_3_13 : rangeCount a 8 3 13 = 5 := by decide +kernel
example : rangeCount a 8 21 21 = 2 := by decide +kernel
example : rangeCount a 8 6 7 = 0 := by decide +kernel

example : lowerBoundCost a 4 0 8 ≤ Nat.log 2 8 + 1 := lowerBoundCost_le a 4 8 0
example : lowerBoundCost a 4 0 8 = 3 := by decide +kernel

theorem a_mono : MonotoneOn' a 0 8 := by
  intro i j _ hij hj
  interval_cases j <;> interval_cases i <;> decide

/-- The count is the number of entries in the range. -/
example : rangeCount a 8 3 13 =
    ((Finset.range 8).filter fun i => 3 ≤ a i ∧ a i ≤ 13).card :=
  rangeCount_eq_card a_mono 3 13

end ComputationalGeometry.Examples.Search
