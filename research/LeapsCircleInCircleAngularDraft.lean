module

public import LeapsInBounds.Statements.CircleInCircle
public import LeapsInBounds.Proofs.CircleInCircleBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.Sort
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Order.Prod.Lex.Basic

public section

/-! Portable angular lower-bound proof draft for the fixed Leaps snapshot.
It depends only on the external statement and Mathlib. -/

namespace LeapsInBounds.CircleInCircle

/-- Coordinate realization through Mathlib's standard orthonormal plane basis. -/
noncomputable def Plane.toComplex (p : Plane) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm p

end LeapsInBounds.CircleInCircle

namespace LeapsInBounds.Proofs.CircleInCircleAngularDraft

open CircleInCircle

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

/-- Normalization changes the real representative but preserves its circular
angle. -/
theorem normalizedArgument_coe_angle (z : ℂ) :
    (normalizedArgument z : Real.Angle) = z.arg := by
  unfold normalizedArgument
  split
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi]
    simp
  · rfl

/-- The entries of a finite planar configuration, sorted by normalized argument
and then by original index. The lexicographic tie-break retains distinct indices
even when multiple points lie on the same ray. -/
noncomputable def angularOrder {n : ℕ} (x : Fin n → Plane) :
    List (ℝ ×ₗ Fin n) :=
  (List.ofFn fun i : Fin n =>
    toLex (normalizedArgument (x i).toComplex, i)).mergeSort
      (fun a b => decide (a ≤ b))

/-- Sorting the angular entries preserves the number of configuration indices. -/
theorem angularOrder_length {n : ℕ} (x : Fin n → Plane) :
    (angularOrder x).length = n := by
  simp [angularOrder]

/-- The angular order is a permutation of all original indexed entries. -/
theorem angularOrder_perm {n : ℕ} (x : Fin n → Plane) :
    List.Perm (angularOrder x) (List.ofFn (fun i : Fin n =>
      toLex (normalizedArgument (x i).toComplex, i))) := by
  unfold angularOrder
  exact List.mergeSort_perm _ _

/-- Distinct source indices remain distinct entries after angular sorting. -/
theorem angularOrder_nodup {n : ℕ} (x : Fin n → Plane) :
    List.Nodup (angularOrder x) := by
  apply (angularOrder_perm x).nodup_iff.mpr
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  have hindex := congrArg (fun e : ℝ ×ₗ Fin n => (ofLex e).2) hij
  simpa using hindex

/-- Every sorted entry records one original point index. -/
theorem angularOrder_entry_exists_index {n : ℕ} (x : Fin n → Plane)
    {e : ℝ ×ₗ Fin n} (he : e ∈ angularOrder x) :
    ∃ i, e = toLex (normalizedArgument (x i).toComplex, i) := by
  have hsource := (angularOrder_perm x).mem_iff.mp he
  rcases List.mem_ofFn.mp hsource with ⟨i, hi⟩
  exact ⟨i, hi.symm⟩

/-- The head and last entries of a nodup list of length at least two differ. -/
theorem head_ne_getLast_of_nodup {α : Type*} {l : List α} (hnodup : l.Nodup)
    (hlen : 2 ≤ l.length) :
    l.head? ≠ some (l.getLast (List.ne_nil_of_length_pos (by omega))) := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b tail =>
      intro heq
      have hnot : a ∉ b :: tail := (List.nodup_cons.mp hnodup).1
      have hmem : (b :: tail).getLast (by simp) ∈ b :: tail :=
        List.getLast_mem (by simp)
      have heq' : a = (b :: tail).getLast (by simp) := by simpa using heq
      exact hnot (heq' ▸ hmem)

/-- The angular entries are in nondecreasing lexicographic order. -/
theorem angularOrder_pairwise {n : ℕ} (x : Fin n → Plane) :
    List.Pairwise (· ≤ ·) (angularOrder x) := by
  simpa [angularOrder, decide_eq_true_eq] using
    (List.pairwise_mergeSort' (r := (· ≤ ·))
      (List.ofFn fun i : Fin n =>
        toLex (normalizedArgument (x i).toComplex, i)))

/-- The normalized arguments in the sorted finite configuration. -/
noncomputable def angularArguments {n : ℕ} (x : Fin n → Plane) : List ℝ :=
  (angularOrder x).map fun e => (ofLex e).1

/-- Projecting to arguments retains every entry in the angular order. -/
theorem angularArguments_length {n : ℕ} (x : Fin n → Plane) :
    (angularArguments x).length = n := by
  simp [angularArguments, angularOrder_length]

/-- The real arguments extracted from `angularOrder` are nondecreasing. -/
theorem angularArguments_pairwise {n : ℕ} (x : Fin n → Plane) :
    List.Pairwise (· ≤ ·) (angularArguments x) := by
  exact List.Pairwise.map (fun e => (ofLex e).1)
    (fun a b hab => (Prod.Lex.le_iff' (α := ℝ) (β := Fin n)).mp hab |>.1)
    (angularOrder_pairwise x)

/-- Every argument in the sorted configuration remains in `[0, 2π]`. -/
theorem angularArguments_mem {n : ℕ} (x : Fin n → Plane) {θ : ℝ}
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

/-- Last entry with a harmless default on the empty list. -/
def lastValue : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | _ :: b :: rest => lastValue (b :: rest)

/-- The last value after mapping a nonempty list is the mapped last entry. -/
theorem lastValue_map_eq_getLast {α : Type*} (f : α → ℝ) : ∀ {l : List α}
    (hne : l ≠ []), lastValue (l.map f) = f (l.getLast hne) := by
  intro l hne
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp [lastValue]
    | cons b tail =>
      have ht : b :: tail ≠ [] := by simp
      simpa [lastValue] using ih ht

/-- The last value of a nonempty list is one of its entries. -/
theorem lastValue_mem : ∀ {l : List ℝ}, l ≠ [] → lastValue l ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp [lastValue]
    | cons b tail =>
      intro _
      simp only [lastValue]
      exact List.mem_cons_of_mem a (ih (by simp))

/-- The head entry of a nonempty list belongs to the list. -/
theorem head_mem_of_ne_nil {l : List ℝ} (hne : l ≠ []) : l.head! ∈ l := by
  cases l with
  | nil => contradiction
  | cons a rest => simp

/-- The first and last arguments of a nonempty sorted configuration still lie
in `[0, 2π]`. -/
theorem angularArguments_endpoints_mem {n : ℕ} (hn : 0 < n)
    (x : Fin n → Plane) :
    0 ≤ (angularArguments x).head! ∧
      lastValue (angularArguments x) ≤ 2 * Real.pi := by
  have hne : angularArguments x ≠ [] := by
    intro h
    have hlen := angularArguments_length x
    simp [h] at hlen
    omega
  have hhead := angularArguments_mem x (head_mem_of_ne_nil hne)
  have hlast := angularArguments_mem x (lastValue_mem hne)
  exact ⟨hhead.1, hlast.2⟩

/-- The first and last sorted arguments retain their corresponding indexed
angular entries. -/
theorem angularArguments_endpoint_entries {n : ℕ} (hn : 0 < n)
    (x : Fin n → Plane) :
    ∃ eFirst eLast, (angularOrder x).head? = some eFirst ∧
      eLast = (angularOrder x).getLast
        (List.ne_nil_of_length_pos (by have := angularOrder_length x; omega)) ∧
      (angularArguments x).head! = (ofLex eFirst).1 ∧
      lastValue (angularArguments x) = (ofLex eLast).1 := by
  have horder : angularOrder x ≠ [] := by
    intro h
    have hlen := angularOrder_length x
    simp [h] at hlen
    omega
  obtain ⟨eFirst, rest, hdecomp⟩ := List.exists_cons_of_ne_nil horder
  refine ⟨eFirst, (angularOrder x).getLast horder, ?_, ?_, ?_, ?_⟩
  · simp [hdecomp]
  · rfl
  · change ((angularOrder x).map (fun e => (ofLex e).1)).head! = _
    rw [hdecomp]
    simp
  · simpa [angularArguments] using
      lastValue_map_eq_getLast (fun a : ℝ ×ₗ Fin n => (ofLex a).1) horder

/-- For at least two points, the first and last entries of the angular order
have distinct original indices. -/
theorem angularArguments_endpoint_indices_ne {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Plane) :
    ∃ eFirst eLast, (angularOrder x).head? = some eFirst ∧
      eLast = (angularOrder x).getLast
        (List.ne_nil_of_length_pos (by have := angularOrder_length x; omega)) ∧
      (ofLex eFirst).2 ≠ (ofLex eLast).2 := by
  obtain ⟨eFirst, eLast, hhead, hlast, _, _⟩ :=
    angularArguments_endpoint_entries (by omega) x
  have horder : angularOrder x ≠ [] := by
    intro h
    have hlen := angularOrder_length x
    simp [h] at hlen
    omega
  have hlen : 2 ≤ (angularOrder x).length := by
    rw [angularOrder_length]
    exact hn
  have hendpoints_ne : eFirst ≠ eLast := by
    intro heq
    have hsame : (angularOrder x).head? =
        some ((angularOrder x).getLast horder) := by
      rw [hhead, heq, hlast]
    exact head_ne_getLast_of_nodup (angularOrder_nodup x) hlen hsame
  have hmemFirst : eFirst ∈ angularOrder x := by
    obtain ⟨rest, hdecomp⟩ := List.head?_eq_some_iff.mp hhead
    rw [hdecomp]
    simp
  have hmemLast : eLast ∈ angularOrder x := by
    rw [hlast]
    exact List.getLast_mem horder
  obtain ⟨i, hi⟩ := angularOrder_entry_exists_index x hmemFirst
  obtain ⟨j, hj⟩ := angularOrder_entry_exists_index x hmemLast
  refine ⟨eFirst, eLast, hhead, hlast, ?_⟩
  intro hidx
  have hij : i = j := by simpa [hi, hj] using hidx
  apply hendpoints_ne
  rw [hi, hj, hij]

/-- A positive-size configuration has at least one sorted argument. -/
theorem angularArguments_ne_nil {n : ℕ} (hn : 0 < n)
    (x : Fin n → Plane) : angularArguments x ≠ [] := by
  intro h
  have hlen := angularArguments_length x
  simp [h] at hlen
  omega

/-- Sum the forward differences between successive entries of a real list. -/
def linearGapSum : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) + linearGapSum (b :: rest)

/-- The adjacent pairs of a list, in their original order. -/
def linearGapPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: linearGapPairs (b :: rest)

/-- Each endpoint of an adjacent pair occurs in the underlying list. -/
theorem mem_endpoints_of_mem_linearGapPairs {α : Type*} {l : List α}
    {a b : α} (h : (a, b) ∈ linearGapPairs l) : a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [linearGapPairs] at h
  | cons c rest ih =>
    cases rest with
    | nil => simp [linearGapPairs] at h
    | cons d tail =>
      simp only [linearGapPairs, List.mem_cons] at h
      rcases h with heq | htail
      · cases heq
        simp
      · obtain ⟨ha, hb⟩ := ih htail
        exact ⟨List.mem_cons_of_mem c ha, List.mem_cons_of_mem c hb⟩

/-- An adjacent pair in a nodup list has distinct entries. -/
theorem ne_of_mem_linearGapPairs {α : Type*} {l : List α} (hl : l.Nodup)
    {a b : α} (h : (a, b) ∈ linearGapPairs l) : a ≠ b := by
  induction l with
  | nil => simp [linearGapPairs] at h
  | cons c rest ih =>
    cases rest with
    | nil => simp [linearGapPairs] at h
    | cons d tail =>
      simp only [linearGapPairs, List.mem_cons] at h
      have hnod := List.nodup_cons.mp hl
      rcases h with heq | htail
      · cases heq
        intro hcd
        apply hnod.1
        simp [hcd]
      · exact ih hnod.2 htail

/-- The endpoints of an adjacent pair of sorted angular entries have distinct
original indices. -/
theorem angularGapPair_indices_ne {n : ℕ} (x : Fin n → Plane)
    {e₁ e₂ : ℝ ×ₗ Fin n}
    (hp : (e₁, e₂) ∈ linearGapPairs (angularOrder x)) :
    (ofLex e₁).2 ≠ (ofLex e₂).2 := by
  have hentries := ne_of_mem_linearGapPairs (angularOrder_nodup x) hp
  have hmem := mem_endpoints_of_mem_linearGapPairs hp
  obtain ⟨i, hi⟩ := angularOrder_entry_exists_index x hmem.1
  obtain ⟨j, hj⟩ := angularOrder_entry_exists_index x hmem.2
  intro hsame
  have hij : i = j := by simpa [hi, hj] using hsame
  exact hentries (by rw [hi, hj, hij])

/-- The list of forward differences between adjacent entries. -/
def linearGaps : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: linearGaps (b :: rest)

/-- Mapping entries maps each adjacent pair componentwise. -/
theorem linearGapPairs_map {α β : Type*} (f : α → β) : ∀ l : List α,
    linearGapPairs (l.map f) = (linearGapPairs l).map (fun p => (f p.1, f p.2)) := by
  intro l
  induction l with
  | nil => simp [linearGapPairs]
  | cons a rest ih =>
    cases rest with
    | nil => simp [linearGapPairs]
    | cons b tail =>
      simp only [List.map_cons, linearGapPairs]
      rw [← List.map_cons]
      rw [ih]

/-- `linearGaps` is the list of differences carried by `linearGapPairs`. -/
theorem linearGaps_eq_map_gapPairs (l : List ℝ) :
    linearGaps l = (linearGapPairs l).map (fun p => p.2 - p.1) := by
  induction l with
  | nil => simp [linearGaps, linearGapPairs]
  | cons a rest ih =>
    cases rest with
    | nil => simp [linearGaps, linearGapPairs]
    | cons b tail => simp [linearGaps, linearGapPairs, ih]

/-- Any linear gap value comes from a consecutive pair of list entries. -/
theorem exists_linearGapPair_of_mem {l : List ℝ} {gap : ℝ}
    (hgap : gap ∈ linearGaps l) :
    ∃ a b, (a, b) ∈ linearGapPairs l ∧ gap = b - a := by
  rw [linearGaps_eq_map_gapPairs] at hgap
  rcases List.mem_map.mp hgap with ⟨⟨a, b⟩, hp, heq⟩
  exact ⟨a, b, hp, heq.symm⟩

/-- A linear angular gap is realized by a consecutive pair of indexed entries
in the sorted order. -/
theorem exists_adjacentAngularEntries_of_linearGap_mem {n : ℕ}
    (x : Fin n → Plane) {gap : ℝ}
    (hgap : gap ∈ linearGaps (angularArguments x)) :
    ∃ e₁ e₂, (e₁, e₂) ∈ linearGapPairs (angularOrder x) ∧
      gap = (ofLex e₂).1 - (ofLex e₁).1 := by
  obtain ⟨a, b, hp, hvalue⟩ := exists_linearGapPair_of_mem hgap
  change (a, b) ∈ linearGapPairs
    ((angularOrder x).map (fun e => (ofLex e).1)) at hp
  rw [linearGapPairs_map] at hp
  rcases List.mem_map.mp hp with ⟨⟨e₁, e₂⟩, he, hpair⟩
  have hpair' := Prod.mk.inj hpair
  rcases hpair' with ⟨rfl, rfl⟩
  exact ⟨e₁, e₂, he, hvalue⟩

/-- A linear angular gap is the difference of normalized arguments of two
distinct original points. -/
theorem exists_distinctIndices_of_linearAngularGap {n : ℕ}
    (x : Fin n → Plane) {gap : ℝ}
    (hgap : gap ∈ linearGaps (angularArguments x)) :
    ∃ i j, i ≠ j ∧ gap = normalizedArgument (x j).toComplex -
      normalizedArgument (x i).toComplex := by
  obtain ⟨e₁, e₂, hp, hval⟩ := exists_adjacentAngularEntries_of_linearGap_mem x hgap
  have hm := mem_endpoints_of_mem_linearGapPairs hp
  obtain ⟨i, hi⟩ := angularOrder_entry_exists_index x hm.1
  obtain ⟨j, hj⟩ := angularOrder_entry_exists_index x hm.2
  refine ⟨i, j, ?_, ?_⟩
  · simpa [hi, hj] using angularGapPair_indices_ne x hp
  · simpa [hi, hj] using hval

/-- A nonempty list of `n` values has `n - 1` linear gaps. -/
theorem linearGaps_length : ∀ {l : List ℝ}, l ≠ [] →
    (linearGaps l).length + 1 = l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp [linearGaps]
    | cons b tail =>
      intro _
      have ht : b :: tail ≠ [] := by simp
      simpa [linearGaps] using congrArg Nat.succ (ih ht)

/-- The sum of `linearGaps` is the recursive sum of adjacent differences. -/
theorem linearGaps_sum : ∀ l : List ℝ, (linearGaps l).sum = linearGapSum l := by
  intro l
  induction l with
  | nil => simp [linearGaps, linearGapSum]
  | cons a rest ih =>
    cases rest with
    | nil => simp [linearGaps, linearGapSum]
    | cons b tail =>
      simp [linearGaps, linearGapSum, ih]

/-- A sorted list has only nonnegative forward gaps. -/
theorem linearGaps_nonneg : ∀ {l : List ℝ}, List.Pairwise (· ≤ ·) l →
    List.Forall (fun gap => 0 ≤ gap) (linearGaps l) := by
  intro l
  induction l with
  | nil => intro; simp [linearGaps]
  | cons a rest ih =>
    cases rest with
    | nil => intro; simp [linearGaps]
    | cons b tail =>
      intro h
      simp only [List.pairwise_cons_cons_iff_of_trans] at h
      simp only [linearGaps]
      simp only [List.forall_cons]
      exact ⟨sub_nonneg.mpr h.1, ih h.2⟩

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

/-- The cyclic gaps between successive entries, including the wraparound gap. -/
noncomputable def cyclicGaps : List ℝ → List ℝ
  | [] => []
  | a :: rest => linearGaps (a :: rest) ++ [2 * Real.pi + a - lastValue (a :: rest)]

/-- The wraparound gap is included among the cyclic gaps of any nonempty list. -/
theorem cyclicGaps_wrap_mem {l : List ℝ} (hne : l ≠ []) :
    2 * Real.pi + l.head! - lastValue l ∈ cyclicGaps l := by
  cases l with
  | nil => contradiction
  | cons a rest =>
    simp [cyclicGaps, List.head!_cons]

/-- Cyclic gaps determined by the sorted arguments of a finite configuration. -/
noncomputable def angularGaps {n : ℕ} (x : Fin n → Plane) : List ℝ :=
  cyclicGaps (angularArguments x)

/-- The wraparound gap is realized by the distinct original indices at the
last and first positions of the angular order. -/
theorem exists_distinctIndices_of_wraparoundAngularGap {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → Plane) :
    ∃ i j, i ≠ j ∧
      2 * Real.pi + normalizedArgument (x j).toComplex -
        normalizedArgument (x i).toComplex ∈ angularGaps x := by
  obtain ⟨eFirst, eLast, hhead, hlast, hfirstArg0, hlastArg0⟩ :=
    angularArguments_endpoint_entries (by omega) x
  have horder : angularOrder x ≠ [] := by
    intro h
    have hlen := angularOrder_length x
    simp [h] at hlen
    omega
  have hmemFirst : eFirst ∈ angularOrder x := by
    obtain ⟨rest, hdecomp⟩ := List.head?_eq_some_iff.mp hhead
    rw [hdecomp]
    simp
  have hmemLast : eLast ∈ angularOrder x := by
    rw [hlast]
    exact List.getLast_mem horder
  obtain ⟨i, hi⟩ := angularOrder_entry_exists_index x hmemLast
  obtain ⟨j, hj⟩ := angularOrder_entry_exists_index x hmemFirst
  have hlen : 2 ≤ (angularOrder x).length := by
    rw [angularOrder_length]
    exact hn
  have hendpoints_ne : eFirst ≠ eLast := by
    intro heq
    have hsame : (angularOrder x).head? =
        some ((angularOrder x).getLast horder) := by
      rw [hhead, heq, hlast]
    exact head_ne_getLast_of_nodup (angularOrder_nodup x) hlen hsame
  have hne' : i ≠ j := by
    intro hij
    apply hendpoints_ne
    rw [hi, hj, hij]
  have hfirstArg : (angularArguments x).head! =
      normalizedArgument (x j).toComplex := by
    rw [hfirstArg0]
    have h := congrArg (fun e : ℝ ×ₗ Fin n => (ofLex e).1) hj
    simpa using h
  have hlastArg : lastValue (angularArguments x) =
      normalizedArgument (x i).toComplex := by
    rw [hlastArg0]
    have h := congrArg (fun e : ℝ ×ₗ Fin n => (ofLex e).1) hi
    simpa using h
  refine ⟨i, j, hne', ?_⟩
  change 2 * Real.pi + normalizedArgument (x j).toComplex -
    normalizedArgument (x i).toComplex ∈ cyclicGaps (angularArguments x)
  rw [← hfirstArg, ← hlastArg]
  exact cyclicGaps_wrap_mem (angularArguments_ne_nil (by omega) x)

/-- Any selected cyclic angular gap comes from two distinct original indices,
including when that gap crosses the zero-angle cut. -/
theorem exists_distinctIndices_of_angularGap_mem {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Plane) {gap : ℝ} (hgap : gap ∈ angularGaps x) :
    ∃ i j, i ≠ j ∧
      (gap = normalizedArgument (x j).toComplex -
          normalizedArgument (x i).toComplex ∨
        gap = 2 * Real.pi + normalizedArgument (x j).toComplex -
          normalizedArgument (x i).toComplex) := by
  have hargs : angularArguments x ≠ [] := angularArguments_ne_nil (by omega) x
  cases hlist : angularArguments x with
  | nil => simp [hlist] at hargs
  | cons first rest =>
    have hgap' : gap ∈ cyclicGaps (angularArguments x) := by
      simpa [angularGaps] using hgap
    rw [hlist, cyclicGaps] at hgap'
    rcases List.mem_append.mp hgap' with hlinear | hwrap
    · obtain ⟨i, j, hne, heq⟩ :=
        exists_distinctIndices_of_linearAngularGap x (by simpa [hlist] using hlinear)
      exact ⟨i, j, hne, Or.inl heq⟩
    · have hvalue : gap = 2 * Real.pi + first - lastValue (first :: rest) := by
        simpa using hwrap
      obtain ⟨eFirst, eLast, hhead, hlastEntry, hfirstArg, hlastArg⟩ :=
        angularArguments_endpoint_entries (by omega) x
      have horder : angularOrder x ≠ [] := by
        intro h
        have hlen := angularOrder_length x
        simp [h] at hlen
        omega
      have hmFirst : eFirst ∈ angularOrder x := by
        obtain ⟨tail, hdecomp⟩ := List.head?_eq_some_iff.mp hhead
        rw [hdecomp]
        simp
      have hmLast : eLast ∈ angularOrder x := by
        rw [hlastEntry]
        exact List.getLast_mem horder
      obtain ⟨j, hj⟩ := angularOrder_entry_exists_index x hmFirst
      obtain ⟨i, hi⟩ := angularOrder_entry_exists_index x hmLast
      have hlen : 2 ≤ (angularOrder x).length := by
        rw [angularOrder_length]
        exact hn
      have hendpoints_ne : eFirst ≠ eLast := by
        intro heq
        have hsame : (angularOrder x).head? =
            some ((angularOrder x).getLast horder) := by
          rw [hhead, heq, hlastEntry]
        exact head_ne_getLast_of_nodup (angularOrder_nodup x) hlen hsame
      have hne : i ≠ j := by
        intro hij
        apply hendpoints_ne
        rw [hi, hj, hij]
      have hfirst : first = normalizedArgument (x j).toComplex := by
        have h := congrArg List.head! hlist
        have h' : first = (angularArguments x).head! := by simpa using h.symm
        have hj' : (ofLex eFirst).1 = normalizedArgument (x j).toComplex := by
          simpa using congrArg (fun e : ℝ ×ₗ Fin n => (ofLex e).1) hj
        rw [h']
        exact hfirstArg.trans hj'
      have hlast : lastValue (first :: rest) = normalizedArgument (x i).toComplex := by
        have h' : lastValue (first :: rest) = lastValue (angularArguments x) := by
          rw [← hlist]
        have hi' : (ofLex eLast).1 = normalizedArgument (x i).toComplex := by
          simpa using congrArg (fun e : ℝ ×ₗ Fin n => (ofLex e).1) hi
        rw [← h'] at hlastArg
        exact hlastArg.trans hi'
      rw [hlast] at hvalue
      rw [hfirst] at hvalue
      exact ⟨i, j, hne, Or.inr hvalue⟩

/-- A nonempty list and its cyclic gaps have the same length. -/
theorem cyclicGaps_length : ∀ {l : List ℝ}, l ≠ [] →
    (cyclicGaps l).length = l.length := by
  intro l
  cases l with
  | nil => simp
  | cons a rest =>
    have hlen := linearGaps_length (by simp : a :: rest ≠ [])
    simpa [cyclicGaps] using hlen

/-- The listed cyclic gaps sum to the abstract telescoping expression. -/
theorem cyclicGaps_sum_eq_cyclicGapSum : ∀ {l : List ℝ}, l ≠ [] →
    (cyclicGaps l).sum = cyclicGapSum l := by
  intro l hne
  cases l with
  | nil => contradiction
  | cons a rest =>
    simp [cyclicGaps, linearGaps_sum, cyclicGapSum, List.head!_cons]

/-- The gaps listed by `cyclicGaps` sum to one full turn. -/
theorem cyclicGaps_sum {l : List ℝ} (hne : l ≠ []) :
    (cyclicGaps l).sum = 2 * Real.pi := by
  rw [cyclicGaps_sum_eq_cyclicGapSum hne]
  exact cyclicGapSum_eq_two_pi hne

/-- Sorted angles in `[0, 2π]` produce nonnegative cyclic gaps. -/
theorem cyclicGaps_nonneg {l : List ℝ}
    (hsort : List.Pairwise (· ≤ ·) l) (hhead : 0 ≤ l.head!)
    (hlast : lastValue l ≤ 2 * Real.pi) :
    List.Forall (fun gap => 0 ≤ gap) (cyclicGaps l) := by
  cases l with
  | nil => simp [cyclicGaps]
  | cons a rest =>
    have hfirst : 0 ≤ a := by simpa using hhead
    have hwrap : 0 ≤ 2 * Real.pi + a - lastValue (a :: rest) := by linarith
    rw [cyclicGaps]
    apply (List.forall_append).2
    constructor
    · exact linearGaps_nonneg hsort
    · simp [hwrap]

/-- There is one cyclic angular gap per point when the configuration is nonempty. -/
theorem angularGaps_length {n : ℕ} (hn : 0 < n) (x : Fin n → Plane) :
    (angularGaps x).length = n := by
  rw [angularGaps, cyclicGaps_length (angularArguments_ne_nil hn x)]
  exact angularArguments_length x

/-- The cyclic angular gaps of a nonempty finite configuration sum to `2π`. -/
theorem angularGaps_sum {n : ℕ} (hn : 0 < n) (x : Fin n → Plane) :
    (angularGaps x).sum = 2 * Real.pi := by
  exact cyclicGaps_sum (angularArguments_ne_nil hn x)

/-- Every cyclic angular gap of a nonempty finite configuration is nonnegative. -/
theorem angularGaps_nonneg {n : ℕ} (hn : 0 < n) (x : Fin n → Plane) :
    List.Forall (fun gap => 0 ≤ gap) (angularGaps x) := by
  unfold angularGaps
  exact cyclicGaps_nonneg (angularArguments_pairwise x)
    (angularArguments_endpoints_mem hn x).1
    (angularArguments_endpoints_mem hn x).2

private theorem sum_gt_length_mul_of_forall_gt :
    ∀ (l : List ℝ) (c : ℝ), l ≠ [] → (∀ a ∈ l, c < a) →
      c * (l.length : ℝ) < l.sum := by
  intro l
  induction l with
  | nil => intro _ hne; contradiction
  | cons a rest ih =>
    intro c _ hall
    have ha : c < a := hall a (by simp)
    cases rest with
    | nil => simpa using ha
    | cons b tail =>
      have htail : b :: tail ≠ [] := by simp
      have hallTail : ∀ z ∈ b :: tail, c < z := by
        intro z hz
        exact hall z (List.mem_cons_of_mem a hz)
      have ht := ih c htail hallTail
      have ht' : c * (↑tail.length + 1) < b + tail.sum := by simpa using ht
      have hmul : c * (↑tail.length + 1 + 1) =
          c * (↑tail.length + 1) + c := by ring
      simp only [List.sum_cons, List.length_cons]
      push_cast
      nlinarith [hmul, ht']

/-- Every nonempty finite real list contains an entry no larger than its mean. -/
theorem exists_mem_le_average {l : List ℝ} (hne : l ≠ []) :
    ∃ a ∈ l, a ≤ l.sum / (l.length : ℝ) := by
  by_contra h
  have hall : ∀ a ∈ l, l.sum / (l.length : ℝ) < a := by
    intro a ha
    exact lt_of_not_ge (fun hle => h ⟨a, ha, hle⟩)
  have hgt := sum_gt_length_mul_of_forall_gt l (l.sum / (l.length : ℝ)) hne hall
  have hlenNat : 0 < l.length := by
    cases l with
    | nil => contradiction
    | cons a rest => simp
  have hlen : 0 < (l.length : ℝ) := Nat.cast_pos.mpr hlenNat
  have hcancel : l.sum / (l.length : ℝ) * (l.length : ℝ) = l.sum :=
    div_mul_cancel₀ _ (ne_of_gt hlen)
  linarith

/-- Among the cyclic gaps of `n` directions there is one no larger than the
mean gap `2π/n`. -/
theorem exists_angularGap_le_average {n : ℕ} (hn : 0 < n)
    (x : Fin n → Plane) :
    ∃ gap ∈ angularGaps x, gap ≤ 2 * Real.pi / (n : ℝ) := by
  have hne : angularGaps x ≠ [] := by
    intro h
    have hlen := angularGaps_length hn x
    simp [h] at hlen
    omega
  obtain ⟨gap, hgap, hmean⟩ := exists_mem_le_average hne
  rw [angularGaps_sum hn x, angularGaps_length hn x] at hmean
  exact ⟨gap, hgap, hmean⟩

/-- Among at least two indexed directions, some two distinct indices realize
a forward cyclic angular gap no larger than the mean gap. -/
theorem exists_distinctIndices_angularGap_le_average {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Plane) :
    ∃ i j, i ≠ j ∧
      (0 ≤ normalizedArgument (x j).toComplex - normalizedArgument (x i).toComplex ∧
          normalizedArgument (x j).toComplex - normalizedArgument (x i).toComplex ≤
            2 * Real.pi / (n : ℝ) ∨
        0 ≤ 2 * Real.pi + normalizedArgument (x j).toComplex -
            normalizedArgument (x i).toComplex ∧
          2 * Real.pi + normalizedArgument (x j).toComplex -
            normalizedArgument (x i).toComplex ≤ 2 * Real.pi / (n : ℝ)) := by
  obtain ⟨gap, hgap, hmean⟩ := exists_angularGap_le_average (by omega) x
  have hnonneg : 0 ≤ gap :=
    (List.forall_iff_forall_mem.mp (angularGaps_nonneg (by omega) x)) gap hgap
  obtain ⟨i, j, hne, hvalue⟩ := exists_distinctIndices_of_angularGap_mem hn x hgap
  rcases hvalue with hlinear | hwrap
  · exact ⟨i, j, hne, Or.inl ⟨hlinear ▸ hnonneg, hlinear ▸ hmean⟩⟩
  · exact ⟨i, j, hne, Or.inr ⟨hwrap ▸ hnonneg, hwrap ▸ hmean⟩⟩


@[simp] theorem Plane.re_toComplex (p : Plane) : p.toComplex.re = p 0 := by
  simp [Plane.toComplex]

@[simp] theorem Plane.im_toComplex (p : Plane) : p.toComplex.im = p 1 := by
  simp [Plane.toComplex]

theorem Plane.norm_toComplex (p : Plane) : ‖p.toComplex‖ = ‖p‖ := by
  simpa [Plane.toComplex] using Complex.orthonormalBasisOneI.repr.symm.norm_map p

theorem Plane.toComplex_ne_zero {p : Plane} (hp : p ≠ 0) : p.toComplex ≠ 0 := by
  intro hz
  apply hp
  apply (Complex.orthonormalBasisOneI.repr.symm).injective
  simpa [Plane.toComplex] using hz

theorem Plane.angle_eq_abs_arg_div {p q : Plane} (hp : p ≠ 0) (hq : q ≠ 0) :
    InnerProductGeometry.angle p q = |Complex.arg (p.toComplex / q.toComplex)| := by
  have hpz := Plane.toComplex_ne_zero hp
  have hqz := Plane.toComplex_ne_zero hq
  calc
    InnerProductGeometry.angle p q =
        InnerProductGeometry.angle p.toComplex q.toComplex := by
      exact (Complex.orthonormalBasisOneI.repr.symm.toLinearIsometry).angle_map p q |>.symm
    _ = |Complex.arg (p.toComplex / q.toComplex)| := Complex.angle_eq_abs_arg hpz hqz

theorem Plane.arg_div_coe_angle {p q : Plane} (hp : p ≠ 0) (hq : q ≠ 0) :
    (Complex.arg (p.toComplex / q.toComplex) : Real.Angle) =
      Complex.arg p.toComplex - Complex.arg q.toComplex :=
  Complex.arg_div_coe_angle (Plane.toComplex_ne_zero hp) (Plane.toComplex_ne_zero hq)

/-- A forward normalized argument difference in `[0, π]` bounds the usual
unoriented angle between the corresponding nonzero vectors. -/
theorem Plane.angle_le_of_normalizedArgument_gap {p q : Plane}
    (hp : p ≠ 0) (hq : q ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδπ : δ ≤ Real.pi)
    (hgap : δ = normalizedArgument q.toComplex - normalizedArgument p.toComplex ∨
      δ = 2 * Real.pi + normalizedArgument q.toComplex -
        normalizedArgument p.toComplex) :
    InnerProductGeometry.angle p q ≤ δ := by
  have hclass : (Complex.arg (q.toComplex / p.toComplex) : Real.Angle) =
      (δ : Real.Angle) := by
    rw [Plane.arg_div_coe_angle hq hp]
    rw [← normalizedArgument_coe_angle q.toComplex,
      ← normalizedArgument_coe_angle p.toComplex]
    rcases hgap with hgap | hgap
    · rw [hgap, Real.Angle.coe_sub]
    · rw [hgap, Real.Angle.coe_sub, Real.Angle.coe_add,
        Real.Angle.coe_two_pi]
      simp
  have harg := (Complex.arg_coe_angle_eq_iff_eq_toReal).mp hclass
  calc
    InnerProductGeometry.angle p q = InnerProductGeometry.angle q p :=
      InnerProductGeometry.angle_comm p q
    _ = |Complex.arg (q.toComplex / p.toComplex)| :=
      Plane.angle_eq_abs_arg_div hq hp
    _ = |(δ : Real.Angle).toReal| := by rw [harg]
    _ = δ := Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨hδ0, hδπ⟩
    _ ≤ δ := le_rfl

theorem exists_distinctIndices_angle_le_average {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Plane) (hnz : ∀ i, x i ≠ 0) :
    ∃ i j, i ≠ j ∧
      InnerProductGeometry.angle (x i) (x j) ≤ 2 * Real.pi / (n : ℝ) := by
  obtain ⟨i, j, hne, hgap⟩ := exists_distinctIndices_angularGap_le_average hn x
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hmeanPi : 2 * Real.pi / (n : ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2
    nlinarith [Real.pi_pos]
  refine ⟨i, j, hne, ?_⟩
  rcases hgap with ⟨hδ0, hδle⟩ | ⟨hδ0, hδle⟩
  · exact le_trans
      (Plane.angle_le_of_normalizedArgument_gap (hnz i) (hnz j)
        (δ := normalizedArgument (x j).toComplex - normalizedArgument (x i).toComplex)
        hδ0 (le_trans hδle hmeanPi) (Or.inl rfl)) hδle
  · exact le_trans
      (Plane.angle_le_of_normalizedArgument_gap (hnz i) (hnz j)
        (δ := 2 * Real.pi + normalizedArgument (x j).toComplex -
          normalizedArgument (x i).toComplex)
        hδ0 (le_trans hδle hmeanPi) (Or.inr rfl)) hδle

/-- A bilinear function on the unit square is bounded by its four corner
values. This is the algebraic step behind the unequal-radius estimate. -/
private theorem unit_square_bilinear_bound {u v c : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    u + v - 2 * c * u * v ≤ max 1 (2 - 2 * c) := by
  let w00 := (1 - u) * (1 - v)
  let w10 := u * (1 - v)
  let w01 := (1 - u) * v
  let w11 := u * v
  have h00 : 0 ≤ w00 := mul_nonneg (by linarith) (by linarith)
  have h10 : 0 ≤ w10 := mul_nonneg hu0 (by linarith)
  have h01 : 0 ≤ w01 := mul_nonneg (by linarith) hv0
  have h11 : 0 ≤ w11 := mul_nonneg hu0 hv0
  have hweights : w00 + w10 + w01 + w11 = 1 := by
    dsimp [w00, w10, w01, w11]
    ring
  have hrepr : u + v - 2 * c * u * v =
      w00 * 0 + w10 * 1 + w01 * 1 + w11 * (2 - 2 * c) := by
    dsimp [w00, w10, w01, w11]
    ring
  have h10M : 1 ≤ max 1 (2 - 2 * c) := le_max_left _ _
  have h11M : 2 - 2 * c ≤ max 1 (2 - 2 * c) := le_max_right _ _
  have hM0 : 0 ≤ max 1 (2 - 2 * c) := by linarith
  calc
    u + v - 2 * c * u * v = w00 * 0 + w10 * 1 + w01 * 1 + w11 * (2 - 2 * c) := hrepr
    _ ≤ w00 * max 1 (2 - 2 * c) + w10 * max 1 (2 - 2 * c) +
        w01 * max 1 (2 - 2 * c) + w11 * max 1 (2 - 2 * c) := by
      gcongr
    _ = max 1 (2 - 2 * c) := by rw [← add_mul, ← add_mul, ← add_mul, hweights, one_mul]

/-- Unequal-radius distance bound for two vectors in the same centered ball.
The maximum accounts for a configuration where one vector is at the origin. -/
theorem norm_sub_le_radial_angle_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    dist x y ≤ ρ * max 1 (2 * Real.sin (InnerProductGeometry.angle x y / 2)) := by
  by_cases hρ0 : ρ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hρ0] using hx) (norm_nonneg _))
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hρ0] using hy) (norm_nonneg _))
    simp [hx0, hy0, hρ0]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    let a := ‖x‖
    let b := ‖y‖
    let θ := InnerProductGeometry.angle x y
    let c := Real.cos θ
    let u := a / ρ
    let v := b / ρ
    let t := 2 * Real.sin (θ / 2)
    let m := max 1 t
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hau0 : 0 ≤ u := div_nonneg ha0 hρ
    have hav0 : 0 ≤ v := div_nonneg hb0 hρ
    have hau1 : u ≤ 1 := (div_le_one hρpos).2 hx
    have hav1 : v ≤ 1 := (div_le_one hρpos).2 hy
    have hpoly := unit_square_bilinear_bound (c := c) hau0 hau1 hav0 hav1
    have hscale : ρ ^ 2 * (u + v - 2 * c * u * v) =
        ρ * a + ρ * b - 2 * c * a * b := by
      dsimp [u, v]
      field_simp [ne_of_gt hρpos]
    have hcosHalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
      rw [show 2 * (θ / 2) / 2 = θ / 2 by ring]
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg x y
    have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi x y
    have ht0 : 0 ≤ t := by
      dsimp [t]
      apply mul_nonneg (by norm_num)
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith
    have htrig : 2 - 2 * c = t ^ 2 := by
      dsimp [c, t]
      nlinarith [hcosHalf]
    have hmaxsq : max 1 (t ^ 2) ≤ m ^ 2 := by
      dsimp [m]
      by_cases ht : 1 ≤ t
      · have htSq : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
        rw [max_eq_right ht, max_eq_right htSq]
      · have htlt : t < 1 := lt_of_not_ge ht
        have htSq : t ^ 2 ≤ 1 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 1 + t)]
        rw [max_eq_left htSq, max_eq_left htlt.le]
        norm_num
    have hcorner : max 1 (2 - 2 * c) ≤ m ^ 2 := by
      rw [htrig]
      exact hmaxsq
    have hdistSq : dist x y ^ 2 ≤ (ρ * m) ^ 2 := by
      have hformula : dist x y ^ 2 = a ^ 2 + b ^ 2 - 2 * c * a * b := by
        dsimp [a, b, c, θ]
        rw [dist_eq_norm]
        nlinarith [InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y]
      have harho : a ≤ ρ := hx
      have hbrho : b ≤ ρ := hy
      have haSq : a ^ 2 ≤ ρ * a := by
        nlinarith [mul_nonneg (sub_nonneg.mpr harho) ha0]
      have hbSq : b ^ 2 ≤ ρ * b := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hbrho) hb0]
      calc
        dist x y ^ 2 = a ^ 2 + b ^ 2 - 2 * c * a * b := hformula
        _ ≤ ρ * a + ρ * b - 2 * c * a * b := by nlinarith [haSq, hbSq]
        _ = ρ ^ 2 * (u + v - 2 * c * u * v) := hscale.symm
        _ ≤ ρ ^ 2 * max 1 (2 - 2 * c) :=
          mul_le_mul_of_nonneg_left hpoly (sq_nonneg ρ)
        _ ≤ ρ ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left hcorner (sq_nonneg ρ)
        _ = (ρ * m) ^ 2 := by ring
    apply (sq_le_sq₀ (dist_nonneg) (mul_nonneg hρ (le_trans (by norm_num) (le_max_left 1 t)))).1
    simpa [m, t, θ] using hdistSq

/-- The chord length between equal-radius vectors is determined by their
unoriented angle. -/
theorem dist_eq_two_mul_radius_sin_half_angle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hxy : ‖x‖ = ‖y‖) :
    dist x y = 2 * ‖x‖ * Real.sin (InnerProductGeometry.angle x y / 2) := by
  let θ := InnerProductGeometry.angle x y
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg x y
  have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi x y
  have hsin : 0 ≤ Real.sin (θ / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith
    · linarith
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    rw [show 2 * (θ / 2) / 2 = θ / 2 by ring]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsq := InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  rw [hxy] at hsq
  have hsq' : dist x y ^ 2 = (2 * ‖x‖ * Real.sin (θ / 2)) ^ 2 := by
    rw [dist_eq_norm]
    dsimp [θ] at hcos hsq
    rw [hxy]
    linear_combination hsq + 2 * ‖y‖ ^ 2 * hcos
  apply (sq_eq_sq₀ (dist_nonneg) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hsin)).1
  simpa [θ] using hsq'

/-- Any `n ≥ 2` points in a radius-`ρ` disk contain a pair whose distance is
at most the angular bound. The origin case is treated directly. -/
theorem exists_pair_dist_le_of_ball {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (x : Fin n → Plane) (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    ∃ i j, i ≠ j ∧
      dist (x i) (x j) ≤ ρ * max 1 (2 * Real.sin (Real.pi / (n : ℝ))) := by
  by_cases hzero : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hzero
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hji⟩ := exists_ne i
    refine ⟨i, j, hji.symm, ?_⟩
    rw [hi, dist_zero_left]
    calc
      ‖x j‖ ≤ ρ := hbound j
      _ = ρ * 1 := by ring
      _ ≤ ρ * max 1 (2 * Real.sin (Real.pi / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hρ
  · have hnz : ∀ i, x i ≠ 0 := by
      intro i hi
      exact hzero ⟨i, hi⟩
    obtain ⟨i, j, hij, hangle⟩ := exists_distinctIndices_angle_le_average hn x hnz
    refine ⟨i, j, hij, ?_⟩
    have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hpiDiv : Real.pi / (n : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2
      nlinarith [Real.pi_pos]
    have hsin : Real.sin (InnerProductGeometry.angle (x i) (x j) / 2) ≤
        Real.sin (Real.pi / (n : ℝ)) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have hangle0 := InnerProductGeometry.angle_nonneg (x i) (x j)
        nlinarith [Real.pi_pos]
      · exact hpiDiv
      · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        have hscale : 2 * Real.pi / (n : ℝ) = (Real.pi / (n : ℝ)) * 2 := by ring
        rw [← hscale]
        exact hangle
    have hmax : max 1 (2 * Real.sin (InnerProductGeometry.angle (x i) (x j) / 2)) ≤
        max 1 (2 * Real.sin (Real.pi / (n : ℝ))) :=
      max_le_max (le_rfl) (mul_le_mul_of_nonneg_left hsin (by norm_num))
    have hradial := norm_sub_le_radial_angle_bound (x i) (x j) hρ (hbound i) (hbound j)
    exact hradial.trans (mul_le_mul_of_nonneg_left hmax hρ)

/-- A packing in a disk of radius `R` gives centers in the radius `R - 1`
disk, with pairwise separation at least two. -/
theorem packing_centers_bounds {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {c : Fin n → Plane}
    (hc : IsPacking R c) :
    1 ≤ R ∧ (∀ i, ‖c i‖ ≤ R - 1) ∧
      ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) := by
  have hR1 :=
    (LeapsInBounds.Proofs.CircleInCircleBasic.center_norm_sq
      (hc.2.1 ⟨0, hn⟩)).1
  refine ⟨hR1, ?_, ?_⟩
  · intro i
    obtain ⟨-, hi⟩ :=
      LeapsInBounds.Proofs.CircleInCircleBasic.center_norm_sq (hc.2.1 i)
    have hnorm : ‖c i‖ ^ 2 = (c i 0) ^ 2 + (c i 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hclear : 0 ≤ R - 1 := by linarith
    apply (sq_le_sq₀ (norm_nonneg _) hclear).1
    rw [hnorm]
    exact hi
  · intro i j hij
    have hsq := LeapsInBounds.Proofs.CircleInCircleBasic.four_le_dist_sq hc hij
    have hnorm : dist (c i) (c j) ^ 2 =
        (c i 0 - c j 0) ^ 2 + (c i 1 - c j 1) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).1
    rw [hnorm]
    nlinarith

/-- External circle-in-circle lower bound from the finite angular theorem. -/
theorem angular_lower_bound {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {c : Fin n → Plane} (hc : IsPacking R c) :
    1 + 2 / max 1 (2 * Real.sin (Real.pi / (n : ℝ))) ≤ R := by
  obtain ⟨hR1, hcenters, hseparated⟩ := packing_centers_bounds (by omega) hc
  let ρ := R - 1
  let M := max 1 (2 * Real.sin (Real.pi / (n : ℝ)))
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith
  obtain ⟨i, j, hij, hnear⟩ :=
    exists_pair_dist_le_of_ball hn hρ c (by simpa [ρ] using hcenters)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hdist := hseparated i j hij
  have hratio : 2 / M ≤ ρ := by
    apply (div_le_iff₀ hM).2
    nlinarith [hnear]
  linarith

/-- For all `n ≥ 6`, the angular factor is at most one. -/
theorem two_sin_pi_div_n_le_one {n : ℕ} (hn : 6 ≤ n) :
    2 * Real.sin (Real.pi / (n : ℝ)) ≤ 1 := by
  have hnR : 6 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlow : 0 ≤ Real.pi / (n : ℝ) := by positivity
  have hupp : Real.pi / (n : ℝ) ≤ Real.pi / 6 := by
    apply (div_le_div_iff₀ (by positivity : 0 < (n : ℝ)) (by norm_num)).2
    nlinarith [Real.pi_pos]
  have hpi6 : Real.pi / 6 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hlow' : -(Real.pi / 2) ≤ Real.pi / (n : ℝ) := by
    linarith [hlow, Real.pi_pos]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two hlow' hpi6 hupp
  rw [Real.sin_pi_div_six] at hsin
  nlinarith

/-- The four-disk lower bound in the external statement's plain form. -/
theorem lower_four : LowerBound 4 (1 + Real.sqrt 2) := by
  intro R c hc
  have h := angular_lower_bound (n := 4) (by norm_num) hc
  norm_num1 at h
  rw [Real.sin_pi_div_four] at h
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hmax : max 1 (2 * (Real.sqrt 2 / 2)) = Real.sqrt 2 := by
    have hmul : 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 := by ring
    rw [hmul, max_eq_right hsqrt]
  simpa [hmax] using h

/-- The six-disk lower bound in the external statement's plain form. -/
theorem lower_six : LowerBound 6 3 := by
  intro R c hc
  have h := angular_lower_bound (n := 6) (by norm_num) hc
  norm_num1 at h
  rw [Real.sin_pi_div_six] at h
  norm_num at h ⊢
  exact h

/-- The seven-disk lower bound follows from the all-`n` angular inequality. -/
theorem lower_seven : LowerBound 7 3 := by
  intro R c hc
  have h := angular_lower_bound (n := 7) (by norm_num) hc
  have hsin := two_sin_pi_div_n_le_one (n := 7) (by norm_num)
  rw [max_eq_left hsin] at h
  norm_num at h ⊢
  exact h

/-- The `n = 4` bound has the exact public Radical syntax. -/
theorem radicalLowerBound_four : RadicalLowerBound 4 [(1, 1), (1, 2)] 1 := by
  simpa [RadicalLowerBound, LowerBound, radical] using lower_four

/-- The `n = 6` bound has the exact public Radical syntax. -/
theorem radicalLowerBound_six : RadicalLowerBound 6 [(3, 1)] 1 := by
  simpa [RadicalLowerBound, LowerBound, radical] using lower_six

/-- The `n = 7` bound has the exact public Radical syntax. -/
theorem radicalLowerBound_seven : RadicalLowerBound 7 [(3, 1)] 1 := by
  simpa [RadicalLowerBound, LowerBound, radical] using lower_seven


end LeapsInBounds.Proofs.CircleInCircleAngularDraft

#print axioms LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_four
#print axioms LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_six
#print axioms LeapsInBounds.Proofs.CircleInCircleAngularDraft.radicalLowerBound_seven
