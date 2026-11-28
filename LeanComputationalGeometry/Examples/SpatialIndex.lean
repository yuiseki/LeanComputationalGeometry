import LeanComputationalGeometry.SpatialIndex.OrthtreeIndex
import LeanComputationalGeometry.SpatialIndex.KdTreeD

/-!
# Spatial indexes, worked

Morton codes in dimension 3, their inverse, an aligned-cell query, the octree partition, the
locality counterexamples in 3-D, a 3-D k-d tree range query and a point-region quadtree query.
-/

namespace ComputationalGeometry.Examples.SpatialIndex

open ComputationalGeometry

/-! ### Morton codes in 3-D -/

/-- Bits of `x = 1 = 01₂`, `y = 2 = 10₂`, `z = 3 = 11₂` interleave to `110 101₂ = 53`. -/
example : mortonD 3 2 ![1, 2, 3] = 53 := by decide
example : decodeD 3 2 53 = ![1, 2, 3] := by decide +kernel
example : mortonEquivD 3 2 (fun i => ![1, 2, 3] i) = 53 := by decide +kernel
example : childDigitD 3 ![1, 0, 1] = 5 := by decide
/-- In 2-D the digit is LeanGeodesy's `2 * (y % 2) + x % 2`. -/
example : childDigitD 2 ![1, 0] = 1 ∧ childDigitD 2 ![0, 1] = 2 := by decide
/-- The ancestor one level up is the code divided by `2^3`. -/
example : mortonD 3 2 ![1, 2, 3] / 8 = mortonD 3 1 ![0, 1, 1] := by decide

/-! ### Aligned-cell query: the octant `[0, 2)^3` is the code interval `[0, 8)` -/

def pts3 : List (Fin 3 → ℕ) := [![0, 0, 0], ![1, 1, 1], ![2, 0, 0], ![1, 2, 3], ![0, 1, 1]]

example : (mortonCellQueryD 3 2 1 ![0, 0, 0] pts3).map (fun p => (p 0, p 1, p 2)) =
    [(0, 0, 0), (1, 1, 1), (0, 1, 1)] := by decide +kernel

/-! ### Octree cells -/

example : (OCell.children (⟨1, ![0, 0, 0]⟩ : OCell 3)).length = 8 := by decide +kernel
example : (OCell.mk 2 ![0, 0, 0]).Contains (OCell.mk 0 ![1, 2, 3]) := by decide
example : ¬ (OCell.mk 1 ![0, 0, 0]).Contains (OCell.mk 0 ![1, 2, 3]) := by decide

/-! ### Counterexamples to locality, in 3-D -/

/-- Edge-adjacent cells `(3, 0, 0)` and `(4, 0, 0)` at level 3 have codes `9` and `64`. -/
example : l1D (![3, 0, 0] : Fin 3 → ℕ) ![4, 0, 0] = 1 ∧
    mortonD 3 3 ![3, 0, 0] = 9 ∧ mortonD 3 3 ![4, 0, 0] = 64 := by decide +kernel
/-- Consecutive codes `7` and `8` at level 2 have cells `(1, 1, 1)` and `(2, 0, 0)`, at L1
distance 3. -/
example : mortonD 3 2 ![1, 1, 1] = 7 ∧ mortonD 3 2 ![2, 0, 0] = 8 ∧
    l1D (![1, 1, 1] : Fin 3 → ℕ) ![2, 0, 0] = 3 := by decide +kernel
example : ¬ ∀ x y : Fin 3 → ℕ, (∀ i, x i < 2 ^ 2) → (∀ i, y i < 2 ^ 2) →
    mortonD 3 2 x + 1 = mortonD 3 2 y → l1D x y = 1 :=
  not_mortonD_consecutive_adjacent (n := 2) (by norm_num) le_rfl
/-- In 1-D there is no jump: the code is the coordinate. -/
example : mortonD 1 3 ![5] = 5 := by decide

/-! ### A 3-D k-d tree -/

def ipts3 : List (Fin 3 → ℤ) := [![0, 0, 0], ![1, 2, 3], ![3, 1, 2], ![2, 2, 2], ![-1, 4, 0]]

example : ((KdTreeD.build 0 ipts3).rangeQuery ⟨![0, 0, 0], ![2, 2, 3]⟩).map
    (fun p => (p 0, p 1, p 2)) = [(0, 0, 0), (1, 2, 3), (2, 2, 2)] := by decide +kernel
/-- An empty box. -/
example : (KdTreeD.build 0 ipts3).rangeQuery ⟨![1, 0, 0], ![0, 5, 5]⟩ = [] := by decide +kernel

example (q : Fin 3 → ℤ) : q ∈ (KdTreeD.build 0 ipts3).rangeQuery ⟨![0, 0, 0], ![2, 2, 3]⟩ ↔
    q ∈ ipts3 ∧ IBox.Mem ⟨![0, 0, 0], ![2, 2, 3]⟩ q :=
  KdTreeD.mem_rangeQuery_build 0 ipts3 _ q

/-! ### A point-region quadtree on the `4 × 4` grid, leaf capacity 1 -/

def npts : List (Fin 2 → ℕ) := [![0, 0], ![1, 3], ![2, 2], ![3, 0], ![3, 3], ![1, 1]]

example : ((PRTree.build 1 2 (fun _ => 0) npts).rangeQuery 2 (fun _ => 0) ⟨![1, 1], ![2, 3]⟩).map
    (fun p => (p 0, p 1)) = [(1, 1), (1, 3), (2, 2)] := by decide +kernel

end ComputationalGeometry.Examples.SpatialIndex
