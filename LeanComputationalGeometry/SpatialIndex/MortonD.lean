import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Morton (Z-order) codes in dimension `d`

A point of the grid `[0, 2^k)^d` is a function `x : Fin d → ℕ`. Its level-`k` Morton code
interleaves the bits of its coordinates: bit `j` of coordinate `i` becomes bit `d * j + i` of the
code. The code is defined by recursion on the level, in the same shape as the 2-D code of
LeanGeodesy (`Geodesy.Tiles.morton`):

  `mortonD d (k + 1) x = 2 ^ d * mortonD d k (x / 2) + childDigitD d x`,

where the child digit `childDigitD d x = ∑ i, (x i % 2) * 2 ^ i` (`childDigitD_eq_sum`) says in
which of the `2^d` children of its parent cell the point lies.

Proved here:

* `mortonD_lt`: codes of level `k` are `< 2 ^ (d * k)` (code length `d * k` bits);
* `decodeD_mortonD`, `mortonD_decodeD`, `mortonEquivD : (Fin d → Fin (2^k)) ≃ Fin (2^(d*k))`:
  encoding and decoding are inverse bijections;
* `mortonD_add`, `mortonD_div_pow`, `mortonD_mod_pow`: the code of the ancestor `j` levels up is
  the code divided by `2 ^ (d * j)` (a prefix of the code); the remainder is the code inside it;
* `mem_cell_iff_mortonD_mem_Ico`, `mem_cell_of_mem_Ico`, `mem_mortonCellQueryD`: the points of an
  aligned cell of side `2^j` are exactly the points whose codes lie in one contiguous interval
  `[c * 2^(d*j), (c + 1) * 2^(d*j))`, so an aligned-cell query on codes is sound and complete;
* `childDigitD_two`, `mortonD_two_succ`: for `d = 2` and `x = ![a, b]` the digit is
  `2 * (b % 2) + a % 2` and the recursion is the one of `Geodesy.Tiles.morton`;
  `mortonD_one`: in dimension 1 the code is the coordinate itself (mod `2^k`).

Not claimed, and refuted instead: the Morton order does **not** preserve distances or adjacency
in dimension `d ≥ 2`.

* `mortonD_adjacent_far`: two edge-adjacent cells (L1 distance 1) whose codes `lo < hi` satisfy
  `3 * lo < hi`, at every level;
* `mortonD_consecutive_far`, `not_mortonD_consecutive_adjacent`: two consecutive codes whose cells
  are at L1 distance `1 + (d - 1) * (2^m - 1)`.

Nothing about query cost beyond the code length and the interval form of aligned cells is proved.
-/

namespace ComputationalGeometry

/-- The child digit: bit `i` is the lowest bit of coordinate `i`, i.e.
`∑ i, (x i % 2) * 2 ^ i` (`childDigitD_eq_sum`). -/
def childDigitD : (d : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d + 1, x => x 0 % 2 + 2 * childDigitD d (Fin.tail x)

theorem childDigitD_eq_sum : ∀ (d : ℕ) (x : Fin d → ℕ),
    childDigitD d x = ∑ i : Fin d, (x i % 2) * 2 ^ (i : ℕ)
  | 0, x => by simp [childDigitD]
  | d + 1, x => by
    rw [childDigitD, childDigitD_eq_sum d, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.tail, Fin.val_succ, pow_succ]; ring

/-- The child digit is one of `2 ^ d` values. -/
theorem childDigitD_lt : ∀ (d : ℕ) (x : Fin d → ℕ), childDigitD d x < 2 ^ d
  | 0, _ => by simp [childDigitD]
  | d + 1, x => by
    have := childDigitD_lt d (Fin.tail x); rw [childDigitD, pow_succ]; omega

/-- The child digit depends only on the parities of the coordinates. -/
theorem childDigitD_congr : ∀ {d : ℕ} {x y : Fin d → ℕ}, (∀ i, x i % 2 = y i % 2) →
    childDigitD d x = childDigitD d y
  | 0, _, _, _ => rfl
  | d + 1, x, y, h => by
    rw [childDigitD, childDigitD, h 0, childDigitD_congr (x := Fin.tail x) (y := Fin.tail y) (fun i => h i.succ)]

/-- Bit `i` of the child digit is the lowest bit of coordinate `i`. -/
theorem childDigitD_bit : ∀ {d : ℕ} (x : Fin d → ℕ) (i : Fin d),
    childDigitD d x / 2 ^ (i : ℕ) % 2 = x i % 2
  | 0, _, i => i.elim0
  | d + 1, x, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [childDigitD, Fin.val_zero, pow_zero, Nat.div_one]; omega
    · have ih := childDigitD_bit (Fin.tail x) j
      rw [childDigitD, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        show (x 0 % 2 + 2 * childDigitD d (Fin.tail x)) / 2 = childDigitD d (Fin.tail x) by omega,
        ih]
      rfl

/-- Reassembling the low `d` bits of `c` gives `c % 2 ^ d`. -/
theorem childDigitD_bits : ∀ (d c : ℕ), childDigitD d (fun i => c / 2 ^ (i : ℕ) % 2) = c % 2 ^ d
  | 0, c => by simp [childDigitD, Nat.mod_one]
  | d + 1, c => by
    have e : (Fin.tail fun i : Fin (d + 1) => c / 2 ^ (i : ℕ) % 2) =
        fun j : Fin d => c / 2 / 2 ^ (j : ℕ) % 2 := by
      funext j; simp [Fin.tail, pow_succ', Nat.div_div_eq_div_mul]
    rw [childDigitD, e, childDigitD_bits d (c / 2), pow_succ', Nat.mod_mul]
    simp

/-- The level-`k` Morton code of `x : Fin d → ℕ`. -/
def mortonD (d : ℕ) : ℕ → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, x => 2 ^ d * mortonD d k (fun i => x i / 2) + childDigitD d x

/-- Decoding: coordinate `i` of the point with level-`k` code `c`. -/
def decodeD (d : ℕ) : ℕ → ℕ → Fin d → ℕ
  | 0, _, _ => 0
  | k + 1, c, i => 2 * decodeD d k (c / 2 ^ d) i + c % 2 ^ d / 2 ^ (i : ℕ) % 2

/-- Arithmetic helper. -/
theorem mul_add_lt_mul {P M N D : ℕ} (hM : M < N) (hD : D < P) : P * M + D < P * N :=
  calc P * M + D < P * M + P := by omega
    _ = P * (M + 1) := by ring
    _ ≤ P * N := Nat.mul_le_mul_left _ hM

/-- **Code range.** A level-`k` code of a point of `[0, 2^k)^d` is `< 2 ^ (d * k)`. -/
theorem mortonD_lt {d : ℕ} : ∀ {k : ℕ} {x : Fin d → ℕ}, (∀ i, x i < 2 ^ k) →
    mortonD d k x < 2 ^ (d * k)
  | 0, _, _ => by simp [mortonD]
  | k + 1, x, hx => by
    have ih := @mortonD_lt d k (fun i => x i / 2) (fun i => by have := hx i; rw [pow_succ] at this; omega)
    rw [mortonD, Nat.mul_succ, pow_add, mul_comm (2 ^ (d * k))]
    exact mul_add_lt_mul ih (childDigitD_lt d x)

theorem decodeD_lt {d : ℕ} : ∀ (k c : ℕ) (i : Fin d), decodeD d k c i < 2 ^ k
  | 0, _, _ => by simp [decodeD]
  | k + 1, c, i => by
    have := decodeD_lt k (c / 2 ^ d) i; rw [decodeD, pow_succ]; omega

/-- Arithmetic helper. -/
theorem mul_add_div_pow {P M D : ℕ} (hD : D < P) : (P * M + D) / P = M := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hD, add_zero]

/-- Arithmetic helper. -/
theorem mul_add_mod_pow {P M D : ℕ} (hD : D < P) : (P * M + D) % P = D := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hD]

/-- **Decoding inverts encoding** on `[0, 2^k)^d`. -/
theorem decodeD_mortonD {d : ℕ} : ∀ {k : ℕ} {x : Fin d → ℕ}, (∀ i, x i < 2 ^ k) →
    decodeD d k (mortonD d k x) = x
  | 0, x, hx => by funext i; have := hx i; simp at this; simp [decodeD, this]
  | k + 1, x, hx => by
    funext i
    have ih := @decodeD_mortonD d k (fun i => x i / 2)
      (fun i => by have := hx i; rw [pow_succ] at this; omega)
    have hD := childDigitD_lt d x
    rw [decodeD, mortonD, mul_add_div_pow hD, mul_add_mod_pow hD, ih, childDigitD_bit]
    show 2 * (x i / 2) + x i % 2 = x i; omega

/-- **Encoding inverts decoding** on codes `< 2 ^ (d * k)`. -/
theorem mortonD_decodeD {d : ℕ} : ∀ {k c : ℕ}, c < 2 ^ (d * k) → mortonD d k (decodeD d k c) = c
  | 0, c, hc => by simp at hc; simp [mortonD, hc]
  | k + 1, c, hc => by
    have hc' : c / 2 ^ d < 2 ^ (d * k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← Nat.mul_succ]; exact hc
    have e1 : (fun i => decodeD d (k + 1) c i / 2) = decodeD d k (c / 2 ^ d) := by
      funext i; simp only [decodeD]; omega
    have e2 : childDigitD d (decodeD d (k + 1) c) = c % 2 ^ d := by
      rw [childDigitD_congr (y := fun i => c % 2 ^ d / 2 ^ (i : ℕ) % 2), childDigitD_bits,
        Nat.mod_mod]
      intro i; simp only [decodeD]; omega
    rw [mortonD, e1, e2, mortonD_decodeD hc', Nat.div_add_mod]

theorem mortonD_inj {d k : ℕ} {x y : Fin d → ℕ} (hx : ∀ i, x i < 2 ^ k) (hy : ∀ i, y i < 2 ^ k)
    (h : mortonD d k x = mortonD d k y) : x = y := by
  rw [← decodeD_mortonD hx, ← decodeD_mortonD hy, h]

/-- **The Morton bijection** between the level-`k` grid and its codes. -/
def mortonEquivD (d k : ℕ) : (Fin d → Fin (2 ^ k)) ≃ Fin (2 ^ (d * k)) where
  toFun x := ⟨mortonD d k (fun i => x i), mortonD_lt fun i => (x i).2⟩
  invFun c i := ⟨decodeD d k c i, decodeD_lt k c i⟩
  left_inv x := by
    funext i; ext
    exact congrFun (decodeD_mortonD (x := fun i => (x i : ℕ)) fun i => (x i).2) i
  right_inv c := Fin.ext (mortonD_decodeD c.2)

/-- Splitting the levels: the low `j` levels and the high `m` levels of a code. -/
theorem mortonD_add {d : ℕ} : ∀ (j m : ℕ) (x : Fin d → ℕ),
    mortonD d (j + m) x = mortonD d j (fun i => x i % 2 ^ j) +
      2 ^ (d * j) * mortonD d m (fun i => x i / 2 ^ j)
  | 0, m, x => by simp [mortonD]
  | j + 1, m, x => by
    have f1 : (fun i => x i % 2 ^ (j + 1) / 2) = fun i => x i / 2 % 2 ^ j := by
      funext i; rw [pow_succ', Nat.mod_mul_right_div_self]
    have f2 : childDigitD d (fun i => x i % 2 ^ (j + 1)) = childDigitD d x :=
      childDigitD_congr fun i => Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    have f3 : (fun i => x i / 2 / 2 ^ j) = fun i => x i / 2 ^ (j + 1) := by
      funext i; rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [show j + 1 + m = (j + m) + 1 by omega, mortonD, mortonD_add j m (fun i => x i / 2), mortonD,
      f1, f2]
    simp only [f3]
    rw [Nat.mul_succ, pow_add]
    ring

/-- **Prefix ↔ ancestor.** Dropping the low `d * j` bits gives the code of the ancestor cell
`j` levels up. -/
theorem mortonD_div_pow {d j k : ℕ} (hj : j ≤ k) (x : Fin d → ℕ) :
    mortonD d k x / 2 ^ (d * j) = mortonD d (k - j) (fun i => x i / 2 ^ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hlt := mortonD_lt (k := j) (x := fun i => x i % 2 ^ j) fun i => Nat.mod_lt _ (by positivity)
  rw [mortonD_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt,
    Nat.add_sub_cancel_left, zero_add]

/-- The low `d * j` bits are the code of the point inside its ancestor cell. -/
theorem mortonD_mod_pow {d j k : ℕ} (hj : j ≤ k) (x : Fin d → ℕ) :
    mortonD d k x % 2 ^ (d * j) = mortonD d j (fun i => x i % 2 ^ j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hlt := mortonD_lt (k := j) (x := fun i => x i % 2 ^ j) fun i => Nat.mod_lt _ (by positivity)
  rw [mortonD_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- The ancestor of a grid point lies in the coarser grid. -/
theorem div_pow_lt {x j k : ℕ} (hj : j ≤ k) (hx : x < 2 ^ k) : x / 2 ^ j < 2 ^ (k - j) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj]; exact hx

/-- `n / q = c` iff `n ∈ [c * q, (c + 1) * q)`. -/
theorem div_eq_iff_mem_Ico {n q c : ℕ} (hq : 0 < q) : n / q = c ↔ c * q ≤ n ∧ n < (c + 1) * q := by
  rw [← Nat.le_div_iff_mul_le hq, ← Nat.div_lt_iff_lt_mul hq]; omega

/-- **An aligned cell is a code interval.** For `x` in the grid and the cell `a` of side `2^j`
(in the grid of side `2^(k-j)`), `x` lies in the cell iff its code lies in
`[c * 2^(d*j), (c+1) * 2^(d*j))`, where `c` is the cell's code. -/
theorem mem_cell_iff_mortonD_mem_Ico {d k j : ℕ} {x a : Fin d → ℕ} (hj : j ≤ k)
    (hx : ∀ i, x i < 2 ^ k) (ha : ∀ i, a i < 2 ^ (k - j)) :
    (∀ i, x i / 2 ^ j = a i) ↔
      mortonD d (k - j) a * 2 ^ (d * j) ≤ mortonD d k x ∧
        mortonD d k x < (mortonD d (k - j) a + 1) * 2 ^ (d * j) := by
  rw [← div_eq_iff_mem_Ico (by positivity), mortonD_div_pow hj]
  constructor
  · intro h; congr 1; funext i; exact h i
  · intro h i
    exact congrFun (mortonD_inj (fun i => div_pow_lt hj (hx i)) ha h) i

/-- Every code of the interval of cell `c` decodes to a point of that cell. -/
theorem mem_cell_of_mem_Ico {d k j c n : ℕ} (hj : j ≤ k) (hc : c < 2 ^ (d * (k - j)))
    (h₁ : c * 2 ^ (d * j) ≤ n) (h₂ : n < (c + 1) * 2 ^ (d * j)) :
    ∀ i, decodeD d k n i / 2 ^ j = decodeD d (k - j) c i := by
  have hn : n < 2 ^ (d * k) := by
    have : (c + 1) * 2 ^ (d * j) ≤ 2 ^ (d * (k - j)) * 2 ^ (d * j) := Nat.mul_le_mul_right _ hc
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj] at this; omega
  rw [mem_cell_iff_mortonD_mem_Ico hj (decodeD_lt k n) (decodeD_lt _ c), mortonD_decodeD hn,
    mortonD_decodeD hc]
  exact ⟨h₁, h₂⟩

/-- **Code length.** -/
theorem mortonD_lt_two_pow_mul {d k : ℕ} {x : Fin d → ℕ} (hx : ∀ i, x i < 2 ^ k) :
    mortonD d k x < 2 ^ (d * k) := mortonD_lt hx

/-! ### Dimension 2 and dimension 1 -/

/-- For `d = 2` the child digit is LeanGeodesy's `childDigit a b = 2 * (b % 2) + a % 2`. -/
theorem childDigitD_two (a b : ℕ) : childDigitD 2 ![a, b] = 2 * (b % 2) + a % 2 := by
  simp [childDigitD, Fin.tail]; omega

theorem mortonD_two_zero (x : Fin 2 → ℕ) : mortonD 2 0 x = 0 := rfl

/-- For `d = 2` the code satisfies the recursion of `Geodesy.Tiles.morton`. -/
theorem mortonD_two_succ (k a b : ℕ) :
    mortonD 2 (k + 1) ![a, b] = 4 * mortonD 2 k ![a / 2, b / 2] + (2 * (b % 2) + a % 2) := by
  have e : (fun i => (![a, b] : Fin 2 → ℕ) i / 2) = ![a / 2, b / 2] := by
    funext i; fin_cases i <;> rfl
  rw [mortonD, e, childDigitD_two]; norm_num

/-- In dimension 1 the Morton code is the coordinate (mod `2^k`): no jumps in 1-D. -/
theorem mortonD_one : ∀ (k : ℕ) (x : Fin 1 → ℕ), mortonD 1 k x = x 0 % 2 ^ k
  | 0, x => by simp [mortonD, Nat.mod_one]
  | k + 1, x => by
    rw [mortonD, mortonD_one k, pow_succ' 2 k, Nat.mod_mul]
    simp [childDigitD]; omega

/-! ### Aligned-cell range query -/

/-- The aligned-cell query over codes: the points whose code lies in the cell's interval. -/
def mortonCellQueryD (d k j : ℕ) (a : Fin d → ℕ) (pts : List (Fin d → ℕ)) : List (Fin d → ℕ) :=
  pts.filter fun p => decide (mortonD d (k - j) a * 2 ^ (d * j) ≤ mortonD d k p ∧
    mortonD d k p < (mortonD d (k - j) a + 1) * 2 ^ (d * j))

/-- **The aligned-cell query is sound and complete.** -/
theorem mem_mortonCellQueryD {d k j : ℕ} {a : Fin d → ℕ} {pts : List (Fin d → ℕ)}
    (hpts : ∀ p ∈ pts, ∀ i, p i < 2 ^ k) (hj : j ≤ k) (ha : ∀ i, a i < 2 ^ (k - j))
    (p : Fin d → ℕ) :
    p ∈ mortonCellQueryD d k j a pts ↔ p ∈ pts ∧ ∀ i, p i / 2 ^ j = a i := by
  unfold mortonCellQueryD
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, (mem_cell_iff_mortonD_mem_Ico hj (hpts p hp) ha).mpr h⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, (mem_cell_iff_mortonD_mem_Ico hj (hpts p hp) ha).mp h⟩

/-! ### Counterexamples to locality -/

/-- The L1 (taxicab) distance between two grid cells. -/
def l1D {d : ℕ} (x y : Fin d → ℕ) : ℕ := ∑ i, Nat.dist (x i) (y i)

/-- The point `(v, 0, …, 0)` of dimension `n + 1`. -/
def axisVec (n v : ℕ) : Fin (n + 1) → ℕ := Fin.cons v fun _ => 0

theorem childDigitD_zero : ∀ d, childDigitD d (fun _ => 0) = 0
  | 0 => rfl
  | d + 1 => by
    show 0 % 2 + 2 * childDigitD d (fun _ => 0) = 0
    rw [childDigitD_zero d]

theorem mortonD_zero {d : ℕ} : ∀ k, mortonD d k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by simp only [mortonD, Nat.zero_div, mortonD_zero k, childDigitD_zero]; rfl

theorem childDigitD_axisVec (n v : ℕ) : childDigitD (n + 1) (axisVec n v) = v % 2 := by
  rw [childDigitD, axisVec, Fin.tail_cons, childDigitD_zero]; simp

theorem axisVec_div (n v q : ℕ) : (fun i => axisVec n v i / q) = axisVec n (v / q) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [axisVec]

theorem axisVec_mod (n v q : ℕ) : (fun i => axisVec n v i % q) = axisVec n (v % q) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [axisVec]

theorem axisVec_zero (n : ℕ) : axisVec n 0 = fun _ => 0 := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [axisVec]

/-- One more level does not change the code of a point that already fits the coarser grid. -/
theorem mortonD_succ_of_lt {d m : ℕ} {x : Fin d → ℕ} (hx : ∀ i, x i < 2 ^ m) :
    mortonD d (m + 1) x = mortonD d m x := by
  rw [mortonD_add m 1]
  have e1 : (fun i => x i % 2 ^ m) = x := funext fun i => Nat.mod_eq_of_lt (hx i)
  have e2 : (fun i => x i / 2 ^ m) = fun _ => 0 := funext fun i => Nat.div_eq_of_lt (hx i)
  rw [e1, e2, mortonD_zero, mul_zero, add_zero]

/-- The code of `(2^m - 1, 0, …, 0)`: `(2^d - 1) * code + 1 = 2^(d*m)`. -/
theorem mortonD_axisVec_ones (n : ℕ) : ∀ m,
    (2 ^ (n + 1) - 1) * mortonD (n + 1) m (axisVec n (2 ^ m - 1)) + 1 = 2 ^ ((n + 1) * m)
  | 0 => by simp [mortonD]
  | m + 1 => by
    have ih := mortonD_axisVec_ones n m
    have h2 := Nat.one_le_two_pow (n := m)
    rw [show 2 ^ ((n + 1) * (m + 1)) = 2 ^ (n + 1) * 2 ^ ((n + 1) * m) by
        rw [Nat.mul_succ, pow_add, mul_comm], mortonD, axisVec_div, childDigitD_axisVec, pow_succ 2 m,
      show (2 ^ m * 2 - 1) / 2 = 2 ^ m - 1 by omega, show (2 ^ m * 2 - 1) % 2 = 1 by omega, ← ih]
    obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ (n + 1) = Q + 1 := ⟨2 ^ (n + 1) - 1, by have := Nat.one_le_two_pow (n := n + 1); omega⟩
    rw [hQ, Nat.add_sub_cancel]; ring

/-- The code of `(2^m, 0, …, 0)` at level `m + 1` is `2^(d*m)`. -/
theorem mortonD_axisVec_pow (n m : ℕ) :
    mortonD (n + 1) (m + 1) (axisVec n (2 ^ m)) = 2 ^ ((n + 1) * m) := by
  rw [mortonD_add m 1, axisVec_mod, axisVec_div, Nat.mod_self, Nat.div_self (by positivity),
    axisVec_zero, mortonD_zero, zero_add, mortonD, childDigitD_axisVec]
  simp [mortonD]

/-- **Edge-adjacent cells with far-apart codes**, in every dimension `d = n + 1 ≥ 2`. -/
theorem mortonD_adjacent_far {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    l1D (axisVec n (2 ^ m - 1)) (axisVec n (2 ^ m)) = 1 ∧
      mortonD (n + 1) (m + 1) (axisVec n (2 ^ m)) = 2 ^ ((n + 1) * m) ∧
      (2 ^ (n + 1) - 1) * mortonD (n + 1) (m + 1) (axisVec n (2 ^ m - 1)) + 1 =
        2 ^ ((n + 1) * m) ∧
      3 * mortonD (n + 1) (m + 1) (axisVec n (2 ^ m - 1)) < 2 ^ ((n + 1) * m) := by
  have h2 := Nat.one_le_two_pow (n := m)
  have hlow : mortonD (n + 1) (m + 1) (axisVec n (2 ^ m - 1)) =
      mortonD (n + 1) m (axisVec n (2 ^ m - 1)) :=
    mortonD_succ_of_lt fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [axisVec]
  have hones := mortonD_axisVec_ones n m
  have h4 : 4 ≤ 2 ^ (n + 1) :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, mortonD_axisVec_pow n m, hlow ▸ hones, ?_⟩
  · simp [l1D, Fin.sum_univ_succ, axisVec, Nat.dist]; omega
  · rw [hlow, ← hones]
    have : 3 * mortonD (n + 1) m (axisVec n (2 ^ m - 1)) ≤
        (2 ^ (n + 1) - 1) * mortonD (n + 1) m (axisVec n (2 ^ m - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem childDigitD_ones : ∀ d, childDigitD d (fun _ => 1) = 2 ^ d - 1
  | 0 => rfl
  | d + 1 => by
    show 1 % 2 + 2 * childDigitD d (fun _ => 1) = 2 ^ (d + 1) - 1
    rw [childDigitD_ones d, pow_succ]
    have := Nat.one_le_two_pow (n := d); omega

/-- The corner `(2^m - 1, …, 2^m - 1)` has the largest code `2^(d*m) - 1`. -/
theorem mortonD_ones (d : ℕ) : ∀ m, mortonD d m (fun _ => 2 ^ m - 1) = 2 ^ (d * m) - 1
  | 0 => by simp [mortonD]
  | m + 1 => by
    have h2 := Nat.one_le_two_pow (n := m)
    have e : (fun _ : Fin d => (2 ^ (m + 1) - 1) / 2) = fun _ => 2 ^ m - 1 := by
      funext; rw [pow_succ]; omega
    have hc : childDigitD d (fun _ => 2 ^ (m + 1) - 1) = 2 ^ d - 1 := by
      rw [← childDigitD_ones d]; apply childDigitD_congr; intro; rw [pow_succ]; omega
    rw [mortonD, e, hc, mortonD_ones d m, Nat.mul_succ, pow_add, Nat.mul_sub_one]
    have hA := Nat.one_le_two_pow (n := d)
    have hB := Nat.one_le_two_pow (n := d * m)
    have : 2 ^ d ≤ 2 ^ d * 2 ^ (d * m) := Nat.le_mul_of_pos_right _ hB
    rw [mul_comm (2 ^ (d * m))]
    omega

/-- **Consecutive codes with far-apart cells**, in every dimension `d = n + 1`: at level
`m + 1` the codes of the corner `(2^m - 1, …, 2^m - 1)` and of `(2^m, 0, …, 0)` are consecutive,
but the cells are at L1 distance `1 + n * (2^m - 1)`. -/
theorem mortonD_consecutive_far (n m : ℕ) :
    mortonD (n + 1) (m + 1) (fun _ => 2 ^ m - 1) + 1 = mortonD (n + 1) (m + 1) (axisVec n (2 ^ m)) ∧
      l1D (fun _ => 2 ^ m - 1) (axisVec n (2 ^ m)) = 1 + n * (2 ^ m - 1) := by
  have h2 := Nat.one_le_two_pow (n := m)
  constructor
  · rw [mortonD_succ_of_lt (fun _ => by omega), mortonD_ones, mortonD_axisVec_pow]
    have := Nat.one_le_two_pow (n := (n + 1) * m); omega
  · simp [l1D, Fin.sum_univ_succ, axisVec, Nat.dist]; omega

/-- From dimension `2` and level `2` on, the Morton order is not a curve of edge-adjacent cells. -/
theorem not_mortonD_consecutive_adjacent {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ¬ ∀ x y : Fin (n + 1) → ℕ, (∀ i, x i < 2 ^ k) → (∀ i, y i < 2 ^ k) →
      mortonD (n + 1) k x + 1 = mortonD (n + 1) k y → l1D x y = 1 := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨e, dist⟩ := mortonD_consecutive_far n m
  have hm : 2 ≤ 2 ^ m :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hpos : 0 < n * (2 ^ m - 1) := Nat.mul_pos (by omega) (by omega)
  have := h _ _ (fun _ => by omega)
    (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [axisVec]; omega) e
  omega

end ComputationalGeometry
