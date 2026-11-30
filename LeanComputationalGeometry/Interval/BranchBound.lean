import LeanComputationalGeometry.Interval.Arith

/-!
# Verified branch and bound

Interval evaluation (`IExpr.ieval`) gives a rational lower bound of an
expression on a box. Bisecting the box and taking the smaller of the two
children's bounds gives a better one, and so on: this is branch and bound,
with every step checked in exact rational arithmetic.

* `Ival.left`, `Ival.right`, `mem_left_or_right`: bisection at the midpoint
  covers the interval; `inBox_split`: bisecting one coordinate of a box covers
  the box.
* `provePos e d B`: accept if the interval lower bound is positive, otherwise
  bisect coordinate `d mod n` and recurse, up to depth `d`. **Soundness**
  (`provePos_sound`): if it returns `true`, then `0 < e(x)` for every `x` in the
  box. The same for `0 ≤` (`proveNonneg_sound`) and for `e(x) ≤ 0` refutations
  (`provePos_false_of_point`: a point of the box with `e ≤ 0` makes
  `provePos` fail at every depth, so a `true` answer is never wrong and a
  counterexample is never accepted).
* `lowerBound e d B`: the branch-and-bound lower bound, the larger of the
  box's own interval bound and the smaller child bound. **Soundness**
  (`lowerBound_le`): `lowerBound e d B ≤ e(x)` on the box.
* `upperAt`: the exact value at a rational point of the box is an upper bound
  of the minimum (`exists_le_upperAt`), so `lowerBound ≤ min ≤ upperAt` brackets
  the global minimum (`min_bracket`).

Completeness is not claimed: an expression that touches zero on the box, such
as `x²` on `[−1, 1]`, is never proved positive at any depth, and the depth
needed in general depends on the expression. Each returned `true` is a proof;
a `false` proves nothing.
-/

namespace ComputationalGeometry.Interval

open IExpr

namespace Ival

/-- The midpoint. -/
def mid (I : Ival) : ℚ := (I.lo + I.hi) / 2

def left (I : Ival) : Ival := ⟨I.lo, I.mid⟩

def right (I : Ival) : Ival := ⟨I.mid, I.hi⟩

theorem mem_left_or_right {I : Ival} {x : ℝ} (h : I.Mem x) : I.left.Mem x ∨ I.right.Mem x := by
  rcases le_total x (I.mid : ℝ) with hm | hm
  · exact Or.inl ⟨h.1, hm⟩
  · exact Or.inr ⟨hm, h.2⟩

end Ival

variable {n : ℕ}

theorem inBox_split {B : Fin n → Ival} {x : Fin n → ℝ} (hx : InBox B x) (i : Fin n) :
    InBox (Function.update B i (B i).left) x ∨ InBox (Function.update B i (B i).right) x := by
  rcases Ival.mem_left_or_right (hx i) with h | h
  · left
    intro j
    by_cases hj : j = i
    · subst hj; simpa using h
    · simpa [Function.update_of_ne hj] using hx j
  · right
    intro j
    by_cases hj : j = i
    · subst hj; simpa using h
    · simpa [Function.update_of_ne hj] using hx j

/-- The coordinate bisected at depth `d`. -/
def splitIdx (h : 0 < n) (d : ℕ) : Fin n := ⟨d % n, Nat.mod_lt _ h⟩

/-- Try to prove `0 < e` on the box `B`, bisecting up to depth `d`. -/
def provePos (e : IExpr n) : ℕ → (Fin n → Ival) → Bool
  | 0, B => decide (0 < (e.ieval B).lo)
  | d + 1, B =>
    decide (0 < (e.ieval B).lo) ||
      (if h : 0 < n then
        provePos e d (Function.update B (splitIdx h d) (B (splitIdx h d)).left) &&
          provePos e d (Function.update B (splitIdx h d) (B (splitIdx h d)).right)
      else false)

/-- Try to prove `0 ≤ e` on the box `B`, bisecting up to depth `d`. -/
def proveNonneg (e : IExpr n) : ℕ → (Fin n → Ival) → Bool
  | 0, B => decide (0 ≤ (e.ieval B).lo)
  | d + 1, B =>
    decide (0 ≤ (e.ieval B).lo) ||
      (if h : 0 < n then
        proveNonneg e d (Function.update B (splitIdx h d) (B (splitIdx h d)).left) &&
          proveNonneg e d (Function.update B (splitIdx h d) (B (splitIdx h d)).right)
      else false)

theorem pos_of_lo {e : IExpr n} {B : Fin n → Ival} {x : Fin n → ℝ} (hx : InBox B x)
    (h : 0 < (e.ieval B).lo) : 0 < e.eval x :=
  lt_of_lt_of_le (by exact_mod_cast h) (e.ieval_mem hx).1

/-- **Soundness of `provePos`.** -/
theorem provePos_sound (e : IExpr n) :
    ∀ (d : ℕ) (B : Fin n → Ival), provePos e d B = true → ∀ x, InBox B x → 0 < e.eval x
  | 0, B, h, x, hx => pos_of_lo hx (by simpa [provePos] using h)
  | d + 1, B, h, x, hx => by
    simp only [provePos, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact pos_of_lo hx h
    · split_ifs at h with hn
      · simp only [Bool.and_eq_true] at h
        rcases inBox_split hx (splitIdx hn d) with hl | hr
        · exact provePos_sound e d _ h.1 x hl
        · exact provePos_sound e d _ h.2 x hr

/-- **Soundness of `proveNonneg`.** -/
theorem proveNonneg_sound (e : IExpr n) :
    ∀ (d : ℕ) (B : Fin n → Ival), proveNonneg e d B = true → ∀ x, InBox B x → 0 ≤ e.eval x
  | 0, B, h, x, hx => le_trans (by exact_mod_cast (by simpa [proveNonneg] using h))
      (e.ieval_mem hx).1
  | d + 1, B, h, x, hx => by
    simp only [proveNonneg, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact le_trans (by exact_mod_cast h) (e.ieval_mem hx).1
    · split_ifs at h with hn
      · simp only [Bool.and_eq_true] at h
        rcases inBox_split hx (splitIdx hn d) with hl | hr
        · exact proveNonneg_sound e d _ h.1 x hl
        · exact proveNonneg_sound e d _ h.2 x hr

/-- **A counterexample is never accepted**: a point of the box where `e ≤ 0`
makes `provePos` return `false` at every depth. -/
theorem provePos_false_of_point (e : IExpr n) (d : ℕ) {B : Fin n → Ival} {x : Fin n → ℝ}
    (hx : InBox B x) (hle : e.eval x ≤ 0) : provePos e d B = false := by
  by_contra h
  have := provePos_sound e d B (by simpa using h) x hx
  linarith

/-- The branch-and-bound lower bound on a box. -/
def lowerBound (e : IExpr n) : ℕ → (Fin n → Ival) → ℚ
  | 0, B => (e.ieval B).lo
  | d + 1, B =>
    if h : 0 < n then
      max (e.ieval B).lo
        (min (lowerBound e d (Function.update B (splitIdx h d) (B (splitIdx h d)).left))
          (lowerBound e d (Function.update B (splitIdx h d) (B (splitIdx h d)).right)))
    else (e.ieval B).lo

/-- **Soundness of the lower bound.** -/
theorem lowerBound_le (e : IExpr n) :
    ∀ (d : ℕ) (B : Fin n → Ival) (x : Fin n → ℝ), InBox B x → (lowerBound e d B : ℝ) ≤ e.eval x
  | 0, B, x, hx => (e.ieval_mem hx).1
  | d + 1, B, x, hx => by
    unfold lowerBound
    split_ifs with hn
    · rw [Rat.cast_max, Rat.cast_min]
      refine max_le (e.ieval_mem hx).1 ?_
      rcases inBox_split hx (splitIdx hn d) with hl | hr
      · exact (min_le_left _ _).trans (lowerBound_le e d _ x hl)
      · exact (min_le_right _ _).trans (lowerBound_le e d _ x hr)
    · exact (e.ieval_mem hx).1

/-- The upper end of the interval value at a rational point. -/
def upperAt (e : IExpr n) (q : Fin n → ℚ) : ℚ := (e.ieval fun i => Ival.const (q i)).hi

/-- A rational point of the box shows that the minimum is at most `upperAt`. -/
theorem exists_le_upperAt (e : IExpr n) {B : Fin n → Ival} (q : Fin n → ℚ)
    (hq : InBox B fun i => (q i : ℝ)) :
    ∃ x, InBox B x ∧ e.eval x ≤ upperAt e q :=
  ⟨_, hq, (e.ieval_mem (B := fun i => Ival.const (q i)) fun i => Ival.const_mem (q i)).2⟩

/-- **The global minimum is bracketed**: `lowerBound` is below every value on
the box, and some value on the box is at most `upperAt`. -/
theorem min_bracket (e : IExpr n) (d : ℕ) {B : Fin n → Ival} (q : Fin n → ℚ)
    (hq : InBox B fun i => (q i : ℝ)) :
    (∀ x, InBox B x → (lowerBound e d B : ℝ) ≤ e.eval x) ∧
      ∃ x, InBox B x ∧ e.eval x ≤ upperAt e q :=
  ⟨lowerBound_le e d B, exists_le_upperAt e q hq⟩

end ComputationalGeometry.Interval
