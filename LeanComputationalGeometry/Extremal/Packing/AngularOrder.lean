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

/-- Distinct source indices remain distinct entries after angular sorting. -/
theorem angularOrder_nodup {n : ℕ} (x : Fin n → Point2D) :
    List.Nodup (angularOrder x) := by
  apply (angularOrder_perm x).nodup_iff.mpr
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  have hindex := congrArg (fun e : ℝ ×ₗ Fin n => (ofLex e).2) hij
  simpa using hindex

/-- Every sorted entry records one original point index. -/
theorem angularOrder_entry_exists_index {n : ℕ} (x : Fin n → Point2D)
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
    (x : Fin n → Point2D) :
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
    (x : Fin n → Point2D) :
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
    (x : Fin n → Point2D) :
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
    (x : Fin n → Point2D) : angularArguments x ≠ [] := by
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
theorem angularGapPair_indices_ne {n : ℕ} (x : Fin n → Point2D)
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
    (x : Fin n → Point2D) {gap : ℝ}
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
    (x : Fin n → Point2D) {gap : ℝ}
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
noncomputable def angularGaps {n : ℕ} (x : Fin n → Point2D) : List ℝ :=
  cyclicGaps (angularArguments x)

/-- The wraparound gap is realized by the distinct original indices at the
last and first positions of the angular order. -/
theorem exists_distinctIndices_of_wraparoundAngularGap {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → Point2D) :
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
theorem angularGaps_length {n : ℕ} (hn : 0 < n) (x : Fin n → Point2D) :
    (angularGaps x).length = n := by
  rw [angularGaps, cyclicGaps_length (angularArguments_ne_nil hn x)]
  exact angularArguments_length x

/-- The cyclic angular gaps of a nonempty finite configuration sum to `2π`. -/
theorem angularGaps_sum {n : ℕ} (hn : 0 < n) (x : Fin n → Point2D) :
    (angularGaps x).sum = 2 * Real.pi := by
  exact cyclicGaps_sum (angularArguments_ne_nil hn x)

/-- Every cyclic angular gap of a nonempty finite configuration is nonnegative. -/
theorem angularGaps_nonneg {n : ℕ} (hn : 0 < n) (x : Fin n → Point2D) :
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
    (x : Fin n → Point2D) :
    ∃ gap ∈ angularGaps x, gap ≤ 2 * Real.pi / (n : ℝ) := by
  have hne : angularGaps x ≠ [] := by
    intro h
    have hlen := angularGaps_length hn x
    simp [h] at hlen
    omega
  obtain ⟨gap, hgap, hmean⟩ := exists_mem_le_average hne
  rw [angularGaps_sum hn x, angularGaps_length hn x] at hmean
  exact ⟨gap, hgap, hmean⟩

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
