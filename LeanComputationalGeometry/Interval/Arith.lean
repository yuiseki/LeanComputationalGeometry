import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact interval arithmetic over the rationals

An interval `Ival` has rational end points; it encloses a real `x` when
`lo ≤ x ≤ hi` (`Ival.Mem`). Every operation is computed in exact rational
arithmetic (no rounding, so no outward rounding is needed), and its
**enclosure theorem** says that it contains every real result of the
operation on enclosed arguments:

* `add_mem`, `neg_mem`, `sub_mem`, `mul_mem` (the four end-point products),
  `sq_mem` (the tight square: `[0, max]` when the interval straddles zero),
  `const_mem`.
* **Inclusion isotonicity** (`Ival.Sub`, `add_sub'`, `neg_sub'`, `mul_sub'`,
  `sq_sub'`): smaller arguments give smaller results. This is what makes
  subdivision useful.
* Exactness on points: a point interval gives a point interval
  (`add_point`, `mul_point`, `sq_point`).

Expressions (`IExpr n`, in `n` real variables) are evaluated in `ℝ`
(`IExpr.eval`) and in interval arithmetic on a box (`IExpr.ieval`);
`IExpr.ieval_mem` is the fundamental theorem of interval arithmetic, and
`IExpr.ieval_mono` its isotonicity. The enclosure is in general not tight:
`x − x` on `[0, 1]` evaluates to `[−1, 1]` (`dependency_example`), since each
occurrence of a variable is treated independently.
-/

namespace ComputationalGeometry.Interval

/-- A closed interval with rational end points (not required to be nonempty). -/
structure Ival where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Ival

/-- `I` encloses the real number `x`. -/
def Mem (I : Ival) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ I.hi

/-- Inclusion of intervals. -/
def Sub (I J : Ival) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem Mem.of_sub {I J : Ival} {x : ℝ} (h : I.Mem x) (hs : I.Sub J) : J.Mem x :=
  ⟨le_trans (by exact_mod_cast hs.1) h.1, le_trans h.2 (by exact_mod_cast hs.2)⟩

/-- The point interval. -/
def const (q : ℚ) : Ival := ⟨q, q⟩

def add (I J : Ival) : Ival := ⟨I.lo + J.lo, I.hi + J.hi⟩

def neg (I : Ival) : Ival := ⟨-I.hi, -I.lo⟩

def sub (I J : Ival) : Ival := add I (neg J)

def mul (I J : Ival) : Ival :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

/-- The tight square of an interval. -/
def sq (I : Ival) : Ival :=
  if 0 ≤ I.lo then ⟨I.lo ^ 2, I.hi ^ 2⟩
  else if I.hi ≤ 0 then ⟨I.hi ^ 2, I.lo ^ 2⟩
  else ⟨0, max (I.lo ^ 2) (I.hi ^ 2)⟩

theorem const_mem (q : ℚ) : (const q).Mem q := ⟨le_rfl, le_rfl⟩

theorem add_mem {I J : Ival} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (add I J).Mem (x + y) := by
  simp only [Mem, add, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg_mem {I : Ival} {x : ℝ} (hx : I.Mem x) : (neg I).Mem (-x) := by
  simp only [Mem, neg, Rat.cast_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem sub_mem {I J : Ival} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (sub I J).Mem (x - y) := by
  rw [sub_eq_add_neg]; exact add_mem hx (neg_mem hy)

/-- `x t` lies between `a t` and `b t` when `x` lies between `a` and `b`. -/
theorem mul_between {a b x t : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * t) (b * t) ≤ x * t ∧ x * t ≤ max (a * t) (b * t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h1 ht),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h2 ht)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h2 ht),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h1 ht)⟩

theorem mul_mem {I J : Ival} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (mul I J).Mem (x * y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hA := mul_between (t := y) hx1 hx2
  have hB := mul_between (t := (I.lo : ℝ)) hy1 hy2
  have hC := mul_between (t := (I.hi : ℝ)) hy1 hy2
  rw [mul_comm (J.lo : ℝ), mul_comm (J.hi : ℝ), mul_comm y] at hB hC
  simp only [Mem, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  constructor
  · exact le_trans (le_min (le_trans (min_le_left _ _) hB.1) (le_trans (min_le_right _ _) hC.1))
      hA.1
  · exact le_trans hA.2 (max_le (le_trans hB.2 (le_max_left _ _)) (le_trans hC.2 (le_max_right _ _)))

theorem sq_mem {I : Ival} {x : ℝ} (hx : I.Mem x) : (sq I).Mem (x ^ 2) := by
  obtain ⟨h1, h2⟩ := hx
  unfold sq
  split_ifs with ha hb
  · have ha' : (0 : ℝ) ≤ I.lo := by exact_mod_cast ha
    simp only [Mem, Rat.cast_pow]
    constructor <;> nlinarith
  · have hb' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hb
    simp only [Mem, Rat.cast_pow]
    constructor <;> nlinarith
  · simp only [Mem, Rat.cast_zero, Rat.cast_max, Rat.cast_pow]
    refine ⟨sq_nonneg x, ?_⟩
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

/-! ### Isotonicity -/

theorem add_sub' {I I' J J' : Ival} (hI : I.Sub I') (hJ : J.Sub J') : (add I J).Sub (add I' J') :=
  ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩

theorem neg_sub' {I I' : Ival} (hI : I.Sub I') : (neg I).Sub (neg I') :=
  ⟨neg_le_neg hI.2, neg_le_neg hI.1⟩

theorem sub_sub' {I I' J J' : Ival} (hI : I.Sub I') (hJ : J.Sub J') :
    (sub I J).Sub (sub I' J') := add_sub' hI (neg_sub' hJ)

/-- Real end points of a nonempty interval are enclosed. -/
theorem lo_mem {I : Ival} (h : I.lo ≤ I.hi) : I.Mem I.lo := ⟨le_rfl, by exact_mod_cast h⟩
theorem hi_mem {I : Ival} (h : I.lo ≤ I.hi) : I.Mem I.hi := ⟨by exact_mod_cast h, le_rfl⟩

theorem cast_le_of_mem {I : Ival} {q : ℚ} (h : I.Mem q) : I.lo ≤ q ∧ q ≤ I.hi :=
  ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem mul_sub' {I I' J J' : Ival} (hI : I.Sub I') (hJ : J.Sub J') (hIne : I.lo ≤ I.hi)
    (hJne : J.lo ≤ J.hi) : (mul I J).Sub (mul I' J') := by
  have m : ∀ a b : ℚ, I.Mem a → J.Mem b → (mul I' J').lo ≤ a * b ∧ a * b ≤ (mul I' J').hi :=
    fun a b ha hb => cast_le_of_mem (by
      have := mul_mem (ha.of_sub hI) (hb.of_sub hJ)
      rwa [← Rat.cast_mul] at this)
  have l1 := m _ _ (lo_mem hIne) (lo_mem hJne)
  have l2 := m _ _ (lo_mem hIne) (hi_mem hJne)
  have l3 := m _ _ (hi_mem hIne) (lo_mem hJne)
  have l4 := m _ _ (hi_mem hIne) (hi_mem hJne)
  exact ⟨le_min (le_min l1.1 l2.1) (le_min l3.1 l4.1), max_le (max_le l1.2 l2.2) (max_le l3.2 l4.2)⟩

theorem sq_lo_attained {I : Ival} (hne : I.lo ≤ I.hi) :
    ∃ a : ℚ, I.lo ≤ a ∧ a ≤ I.hi ∧ (sq I).lo = a ^ 2 := by
  unfold sq
  split_ifs with h1 h2
  · exact ⟨I.lo, le_rfl, hne, rfl⟩
  · exact ⟨I.hi, hne, le_rfl, rfl⟩
  · exact ⟨0, by push Not at h1; exact h1.le, by push Not at h2; exact h2.le, by simp⟩

theorem sq_hi_le (I : Ival) : (sq I).hi ≤ max (I.lo ^ 2) (I.hi ^ 2) := by
  unfold sq
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _
  · exact le_rfl

theorem sq_sub' {I I' : Ival} (hI : I.Sub I') (hne : I.lo ≤ I.hi) : (sq I).Sub (sq I') := by
  have m : ∀ a : ℚ, I.lo ≤ a → a ≤ I.hi → (sq I').lo ≤ a ^ 2 ∧ a ^ 2 ≤ (sq I').hi :=
    fun a h1 h2 => cast_le_of_mem (by
      have := sq_mem ((show I.Mem a from ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩).of_sub hI)
      rwa [← Rat.cast_pow] at this)
  obtain ⟨a, ha1, ha2, ha⟩ := sq_lo_attained hne
  refine ⟨ha ▸ (m a ha1 ha2).1, (sq_hi_le I).trans (max_le (m _ le_rfl hne).2 (m _ hne le_rfl).2)⟩

/-! ### Exactness on points -/

theorem add_point (p q : ℚ) : add (const p) (const q) = const (p + q) := rfl

theorem mul_point (p q : ℚ) : mul (const p) (const q) = const (p * q) := by
  simp [mul, const]

theorem sq_point (q : ℚ) : sq (const q) = const (q ^ 2) := by
  unfold sq const
  split_ifs with h1 h2
  · rfl
  · rfl
  · exfalso; simp only at h1 h2; linarith

end Ival

/-! ## Expressions -/

/-- Arithmetic expressions in `n` real variables with rational constants. -/
inductive IExpr (n : ℕ) where
  | const (q : ℚ)
  | var (i : Fin n)
  | add (a b : IExpr n)
  | neg (a : IExpr n)
  | mul (a b : IExpr n)
  | sq (a : IExpr n)
  deriving Repr

namespace IExpr

variable {n : ℕ}

/-- The real value. -/
noncomputable def eval : IExpr n → (Fin n → ℝ) → ℝ
  | const q, _ => q
  | var i, x => x i
  | add a b, x => a.eval x + b.eval x
  | neg a, x => -a.eval x
  | mul a b, x => a.eval x * b.eval x
  | sq a, x => a.eval x ^ 2

/-- The interval value on a box. -/
def ieval : IExpr n → (Fin n → Ival) → Ival
  | const q, _ => Ival.const q
  | var i, B => B i
  | add a b, B => Ival.add (a.ieval B) (b.ieval B)
  | neg a, B => Ival.neg (a.ieval B)
  | mul a b, B => Ival.mul (a.ieval B) (b.ieval B)
  | sq a, B => Ival.sq (a.ieval B)

/-- A box `B` encloses the point `x`. -/
def InBox (B : Fin n → Ival) (x : Fin n → ℝ) : Prop := ∀ i, (B i).Mem (x i)

/-- **Fundamental theorem of interval arithmetic.** -/
theorem ieval_mem (e : IExpr n) {B : Fin n → Ival} {x : Fin n → ℝ} (hx : InBox B x) :
    (e.ieval B).Mem (e.eval x) := by
  induction e with
  | const q => exact Ival.const_mem q
  | var i => exact hx i
  | add a b ha hb => exact Ival.add_mem ha hb
  | neg a ha => exact Ival.neg_mem ha
  | mul a b ha hb => exact Ival.mul_mem ha hb
  | sq a ha => exact Ival.sq_mem ha

/-- The interval value is nonempty on a nonempty box. -/
theorem ieval_nonempty (e : IExpr n) {B : Fin n → Ival} (hB : ∀ i, (B i).lo ≤ (B i).hi) :
    (e.ieval B).lo ≤ (e.ieval B).hi := by
  have hx : InBox B fun i => ((B i).lo : ℝ) := fun i => Ival.lo_mem (hB i)
  have := e.ieval_mem hx
  exact_mod_cast this.1.trans this.2

/-- **Inclusion isotonicity**: a smaller nonempty box gives a smaller interval. -/
theorem ieval_mono (e : IExpr n) {B B' : Fin n → Ival} (hB : ∀ i, (B i).lo ≤ (B i).hi)
    (hs : ∀ i, (B i).Sub (B' i)) : (e.ieval B).Sub (e.ieval B') := by
  induction e with
  | const q => exact ⟨le_rfl, le_rfl⟩
  | var i => exact hs i
  | add a b ha hb => exact Ival.add_sub' ha hb
  | neg a ha => exact Ival.neg_sub' ha
  | mul a b ha hb => exact Ival.mul_sub' ha hb (a.ieval_nonempty hB) (b.ieval_nonempty hB)
  | sq a ha => exact Ival.sq_sub' ha (a.ieval_nonempty hB)

/-- Subtraction as an expression. -/
def sub (a b : IExpr n) : IExpr n := add a (neg b)

theorem eval_sub (a b : IExpr n) (x : Fin n → ℝ) : (sub a b).eval x = a.eval x - b.eval x := by
  simp [sub, eval, sub_eq_add_neg]

/-- **The dependency problem**: `x − x` on `[0, 1]` evaluates to `[−1, 1]`,
not `[0, 0]`. -/
theorem dependency_example :
    (sub (var 0) (var 0) : IExpr 1).ieval (fun _ => ⟨0, 1⟩) = ⟨-1, 1⟩ := by
  decide +kernel

end IExpr

end ComputationalGeometry.Interval
