import LeanComputationalGeometry.Point
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Angle
import Mathlib.Data.List.Sort
import Mathlib.Order.Prod.Lex.Basic

/-! # Polar coordinates for planar configurations -/

namespace ComputationalGeometry

/-- Choose the representative of a complex argument in the interval
`(0, 2π]`, keeping zero at the equivalent endpoint `2π`. This normalization
is convenient for sorting finitely many directions without identifying their
indices. -/
noncomputable def normalizedArgument (z : ℂ) : ℝ :=
  if z.arg ≤ 0 then z.arg + 2 * Real.pi else z.arg

/-- The normalized argument lies in the closed interval `[0, 2π]`. -/
theorem normalizedArgument_mem (z : ℂ) :
    0 ≤ normalizedArgument z ∧ normalizedArgument z ≤ 2 * Real.pi := by
  have hz := z.arg_mem_Ioc
  unfold normalizedArgument
  by_cases h : z.arg ≤ 0
  · rw [ite_eq_left h]
    constructor <;> nlinarith [hz.1, hz.2, Real.pi_pos]
  · rw [ite_eq_right (by simpa using h)]
    constructor
    · exact le_of_lt (lt_of_not_ge h)
    · nlinarith [hz.2, Real.pi_pos]

/-- Identify a planar point with the complex number having the same coordinates. -/
noncomputable def Point2D.toComplex (p : Point2D) : ℂ := p.x + p.y * Complex.I

/-- The entries of a finite planar configuration, sorted by normalized argument
and then by original index. The lexicographic tie-break retains distinct indices
even when multiple points lie on the same ray. -/
noncomputable def angularOrder {n : ℕ} (x : Fin n → Point2D) :
    List (ℝ ×ₗ Fin n) :=
  (List.ofFn fun i : Fin n =>
    toLex (normalizedArgument (x i).toComplex, i)).mergeSort
      (fun a b => decide (a ≤ b))

/-- Sorting the angular entries preserves the number of configuration indices. -/
theorem angularOrder_length {n : ℕ} (x : Fin n → Point2D) :
    (angularOrder x).length = n := by
  simp [angularOrder]

/-- The angular order is a permutation of all original indexed entries. -/
theorem angularOrder_perm {n : ℕ} (x : Fin n → Point2D) :
    List.Perm (angularOrder x) (List.ofFn (fun i : Fin n =>
      toLex (normalizedArgument (x i).toComplex, i))) := by
  unfold angularOrder
  exact List.mergeSort_perm _ _

/-- The angular entries are in nondecreasing lexicographic order. -/
theorem angularOrder_pairwise {n : ℕ} (x : Fin n → Point2D) :
    List.Pairwise (· ≤ ·) (angularOrder x) := by
  simpa [angularOrder, decide_eq_true_eq] using
    (List.pairwise_mergeSort' (r := (· ≤ ·))
      (List.ofFn fun i : Fin n =>
        toLex (normalizedArgument (x i).toComplex, i)))

/-- The normalized arguments in the sorted finite configuration. -/
noncomputable def angularArguments {n : ℕ} (x : Fin n → Point2D) : List ℝ :=
  (angularOrder x).map fun e => (ofLex e).1

/-- Projecting to arguments retains every entry in the angular order. -/
theorem angularArguments_length {n : ℕ} (x : Fin n → Point2D) :
    (angularArguments x).length = n := by
  simp [angularArguments, angularOrder_length]

/-- The real arguments extracted from `angularOrder` are nondecreasing. -/
theorem angularArguments_pairwise {n : ℕ} (x : Fin n → Point2D) :
    List.Pairwise (· ≤ ·) (angularArguments x) := by
  exact List.Pairwise.map (fun e => (ofLex e).1)
    (fun a b hab => (Prod.Lex.le_iff' (α := ℝ) (β := Fin n)).mp hab |>.1)
    (angularOrder_pairwise x)

/-- Every argument in the sorted configuration remains in `[0, 2π]`. -/
theorem angularArguments_mem {n : ℕ} (x : Fin n → Point2D) {θ : ℝ}
    (hθ : θ ∈ angularArguments x) : 0 ≤ θ ∧ θ ≤ 2 * Real.pi := by
  change θ ∈ (angularOrder x).map (fun e => (ofLex e).1) at hθ
  rcases List.mem_map.mp hθ with ⟨e, he, rfl⟩
  have hsrc : e ∈ List.ofFn (fun i : Fin n =>
      toLex (normalizedArgument (x i).toComplex, i)) :=
    (angularOrder_perm x).mem_iff.mp he
  rcases List.mem_ofFn.mp hsrc with ⟨i, hi⟩
  have harg : (ofLex e).1 = normalizedArgument (x i).toComplex := by
    simpa using congrArg (fun a : ℝ ×ₗ Fin n => (ofLex a).1) hi.symm
  rw [harg]
  exact normalizedArgument_mem _

/-- Sum the forward differences between successive entries of a real list. -/
def linearGapSum : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) + linearGapSum (b :: rest)

/-- A nondecreasing real list has nonnegative total forward gap. -/
theorem linearGapSum_nonneg : ∀ {l : List ℝ}, List.Pairwise (· ≤ ·) l →
    0 ≤ linearGapSum l := by
  intro l
  induction l with
  | nil => intro; simp [linearGapSum]
  | cons a rest ih =>
    cases rest with
    | nil => intro; simp [linearGapSum]
    | cons b tail =>
      intro h
      simp only [List.pairwise_cons_cons_iff_of_trans] at h
      change 0 ≤ (b - a) + linearGapSum (b :: tail)
      exact add_nonneg (sub_nonneg.mpr h.1) (ih h.2)

/-- Last entry with a harmless default on the empty list. -/
def lastValue : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | _ :: b :: rest => lastValue (b :: rest)

/-- The adjacent differences telescope from the first value to the last. -/
theorem linearGapSum_eq_last_sub_head : ∀ {l : List ℝ}, l ≠ [] →
    linearGapSum l = lastValue l - l.head! := by
  intro l
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp [linearGapSum, lastValue]
    | cons b tail =>
      intro _
      have ht : b :: tail ≠ [] := by simp
      simp [linearGapSum, lastValue, ih ht]

/-- Add the wraparound gap from the last entry to the first on a circle of
circumference `2π`. -/
noncomputable def cyclicGapSum (l : List ℝ) : ℝ :=
  linearGapSum l + (2 * Real.pi + l.head! - lastValue l)

/-- The forward adjacent gaps and the wraparound gap sum to one full turn. -/
theorem cyclicGapSum_eq_two_pi {l : List ℝ} (hne : l ≠ []) :
    cyclicGapSum l = 2 * Real.pi := by
  rw [cyclicGapSum, linearGapSum_eq_last_sub_head hne]
  ring

/-- A sorted list with its endpoints in one full-turn interval has nonnegative
adjacent and wraparound gaps. -/
theorem cyclicGapSum_nonneg {l : List ℝ}
    (hsort : List.Pairwise (· ≤ ·) l) (hhead : 0 ≤ l.head!)
    (hlast : lastValue l ≤ 2 * Real.pi) :
    0 ≤ cyclicGapSum l := by
  have hlinear := linearGapSum_nonneg hsort
  unfold cyclicGapSum
  apply add_nonneg hlinear
  linarith

@[simp] theorem Point2D.re_toComplex (p : Point2D) : p.toComplex.re = p.x := by
  simp [Point2D.toComplex]

@[simp] theorem Point2D.im_toComplex (p : Point2D) : p.toComplex.im = p.y := by
  simp [Point2D.toComplex]

theorem Point2D.norm_toComplex (p : Point2D) : ‖p.toComplex‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [← Complex.normSq_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp [Point2D.toComplex, Point2D.x, Point2D.y, Complex.normSq]
  ring

theorem Point2D.toComplex_ne_zero {p : Point2D} (hp : p ≠ 0) : p.toComplex ≠ 0 := by
  intro h
  apply hp
  apply Point2D.ext
  · have := congrArg Complex.re h
    simpa using this
  · have := congrArg Complex.im h
    simpa using this

theorem Point2D.inner_toComplex (p q : Point2D) :
    inner ℝ p q = inner ℝ p.toComplex q.toComplex := by
  have hsub : (p - q).toComplex = p.toComplex - q.toComplex := by
    apply Complex.ext
    · simp [Point2D.toComplex, Point2D.x_sub]
    · simp [Point2D.toComplex, Point2D.y_sub]
  have hnormSub : ‖p.toComplex - q.toComplex‖ = ‖p - q‖ := by
    rw [← hsub, Point2D.norm_toComplex]
  have hpq := norm_sub_sq_real p q
  have hzw := norm_sub_sq_real p.toComplex q.toComplex
  rw [hnormSub, Point2D.norm_toComplex p, Point2D.norm_toComplex q] at hzw
  nlinarith [hpq, hzw]

/-- The normed-space angle equals the magnitude of the complex argument
difference. The nonzero hypotheses exclude the origin, where this identity
does not hold for Mathlib's convention that the angle to zero is `π/2`. -/
theorem Point2D.angle_eq_abs_arg_div {p q : Point2D} (hp : p ≠ 0) (hq : q ≠ 0) :
    InnerProductGeometry.angle p q = |Complex.arg (p.toComplex / q.toComplex)| := by
  have hpz := Point2D.toComplex_ne_zero hp
  have hqz := Point2D.toComplex_ne_zero hq
  calc
    InnerProductGeometry.angle p q = InnerProductGeometry.angle p.toComplex q.toComplex := by
      unfold InnerProductGeometry.angle
      rw [Point2D.inner_toComplex, Point2D.norm_toComplex p, Point2D.norm_toComplex q]
    _ = |Complex.arg (p.toComplex / q.toComplex)| :=
      Complex.angle_eq_abs_arg hpz hqz

/-- The oriented angle difference between two nonzero planar points is the
argument of the quotient of their associated complex numbers. -/
theorem Point2D.arg_div_coe_angle {p q : Point2D} (hp : p ≠ 0) (hq : q ≠ 0) :
    (Complex.arg (p.toComplex / q.toComplex) : Real.Angle) =
      Complex.arg p.toComplex - Complex.arg q.toComplex :=
  Complex.arg_div_coe_angle (Point2D.toComplex_ne_zero hp) (Point2D.toComplex_ne_zero hq)

/-- Every nonzero planar point is a nonnegative radial multiple of the direction
given by its complex argument. -/
theorem Point2D.exists_polar (p : Point2D) (hp : p ≠ 0) :
    ∃ θ : ℝ, 0 < ‖p‖ ∧ p = ‖p‖ • Point2D.mk (Real.cos θ) (Real.sin θ) := by
  let θ := Complex.arg p.toComplex
  refine ⟨θ, norm_pos_iff.mpr hp, ?_⟩
  rw [← Point2D.norm_toComplex p]
  apply Point2D.ext
  · change p.x = ‖p.toComplex‖ * Real.cos θ
    simp [θ]
  · change p.y = ‖p.toComplex‖ * Real.sin θ
    simp [θ]

end ComputationalGeometry
