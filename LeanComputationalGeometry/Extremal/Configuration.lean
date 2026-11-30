import LeanComputationalGeometry.Extremal.Maximin
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Extremal problems on finite configurations: the general theory

`Extremal/Maximin.lean` treats scores of triples (the Heilbronn problem). This
file treats a score of any arity `k` and then the most common case, the
distance of pairs (separation, packing, Tammes-type problems), in an
arbitrary metric space.

## Scores of `k` points

A configuration is `x : Fin n → α`; a `k`-subconfiguration is `x ∘ σ` for an
embedding `σ : Fin k ↪ Fin n` (an ordered choice of `k` distinct indices).
`IsSpread k f K a x`: every point is in `K` and every `k`-subconfiguration
scores at least `a`.

* Relabelling (`isSpread_comp_perm`) needs no symmetry of `f`, because every
  ordering of every `k`-subset is scored.
* Restriction to a subconfiguration (`IsSpread.comp_embedding`), hence the
  optimum is antitone in `n` (`IsSpread.of_succ`).
* Maps keeping `K` and the score (`IsSpread.map`).
* **Existence of an optimum** (`exists_optimal`) for `k ≤ n`, compact
  nonempty `K` and continuous `f`.
* The triple version of `Maximin.lean` is the case `k = 3`
  (`isSpread3_iff`), for any `f`.

## Separation (`k = 2`, score the distance)

`IsSep K δ x`: points in `K`, pairwise at distance at least `δ`
(`isSep_iff_isSpread`).

* `IsSep.injective`: with `δ > 0` the points are distinct.
* **Pigeonhole against coverings** (`IsSep.le_of_cover`): if `K` is covered by
  `m < n` closed balls of radius `r`, every `n`-point configuration in `K` has
  separation at most `2 r`.
* **The optimum tends to zero** in a compact set
  (`IsSep.eventually_le`): for every `ε > 0`, beyond some `N` no configuration
  of `n ≥ N` points of `K` is more than `ε`-separated.
* **Maximal packings cover** (`IsSep.snoc`, `exists_cover_of_not_isSep`): a
  separated configuration to which no point of `K` can be added is a covering
  of `K` by open balls of radius `δ`; if no `n + 1` points of `K` are
  `δ`-separated, then at most `n` points of `K` cover it at radius `δ`
  (packing numbers bound covering numbers).
* Isometries and similarities: `IsSep.isometry`, `IsSep.smul` (scaling by `c`
  scales the separation by `|c|`).

General position is not assumed anywhere: repeated points are allowed in the
definitions and excluded only by `δ > 0`.
-/

namespace ComputationalGeometry

open Set Filter Metric
open scoped Pointwise

variable {α : Type*}

/-! ## Scores of `k` points -/

/-- All points in `K`, and every `k`-subconfiguration scores at least `a`. -/
def IsSpread (k : ℕ) {n : ℕ} (f : (Fin k → α) → ℝ) (K : Set α) (a : ℝ) (x : Fin n → α) :
    Prop :=
  (∀ i, x i ∈ K) ∧ ∀ σ : Fin k ↪ Fin n, a ≤ f (x ∘ σ)

variable {k n : ℕ} {f : (Fin k → α) → ℝ} {K : Set α} {a : ℝ}

theorem IsSpread.mono {x : Fin n → α} {b : ℝ} (h : IsSpread k f K a x) (hb : b ≤ a) :
    IsSpread k f K b x :=
  ⟨h.1, fun σ => hb.trans (h.2 σ)⟩

/-- A larger region keeps the bound. -/
theorem IsSpread.mono_set {x : Fin n → α} {L : Set α} (h : IsSpread k f K a x) (hKL : K ⊆ L) :
    IsSpread k f L a x :=
  ⟨fun i => hKL (h.1 i), h.2⟩

/-- **Restriction**: a subconfiguration keeps the bound. -/
theorem IsSpread.comp_embedding {m : ℕ} {x : Fin n → α} (h : IsSpread k f K a x)
    (e : Fin m ↪ Fin n) : IsSpread k f K a (x ∘ e) :=
  ⟨fun i => h.1 (e i), fun σ => by simpa [Function.comp_assoc] using h.2 (σ.trans e)⟩

/-- **Relabelling** changes nothing, for any score. -/
theorem isSpread_comp_perm (x : Fin n → α) (τ : Equiv.Perm (Fin n)) :
    IsSpread k f K a (x ∘ τ) ↔ IsSpread k f K a x := by
  refine ⟨fun h => ?_, fun h => h.comp_embedding τ.toEmbedding⟩
  have := h.comp_embedding τ.symm.toEmbedding
  simpa [Function.comp_assoc] using this

/-- Deleting the last point keeps the bound: the optimum does not increase
with `n`. -/
theorem IsSpread.of_succ {x : Fin (n + 1) → α} (h : IsSpread k f K a x) :
    IsSpread k f K a (x ∘ Fin.castSucc) :=
  h.comp_embedding (Fin.castSuccEmb)

/-- A map that keeps `K` and the score keeps the bound. -/
theorem IsSpread.map {x : Fin n → α} (g : α → α) (hK : ∀ p ∈ K, g p ∈ K)
    (hf : ∀ y : Fin k → α, f (g ∘ y) = f y) (h : IsSpread k f K a x) :
    IsSpread k f K a (g ∘ x) :=
  ⟨fun i => hK _ (h.1 i), fun σ => by
    have := hf (x ∘ σ)
    rw [Function.comp_assoc, this]
    exact h.2 σ⟩

theorem embeddings_nonempty (hk : k ≤ n) : (Finset.univ : Finset (Fin k ↪ Fin n)).Nonempty :=
  ⟨Fin.castLEEmb hk, Finset.mem_univ _⟩

/-- The least score over the `k`-subconfigurations. -/
noncomputable def minScore (hk : k ≤ n) (f : (Fin k → α) → ℝ) (x : Fin n → α) : ℝ :=
  Finset.univ.inf' (embeddings_nonempty hk) fun σ : Fin k ↪ Fin n => f (x ∘ σ)

theorem isSpread_minScore (hk : k ≤ n) {x : Fin n → α} (hK : ∀ i, x i ∈ K) :
    IsSpread k f K (minScore hk f x) x :=
  ⟨hK, fun σ => Finset.inf'_le _ (Finset.mem_univ σ)⟩

theorem le_minScore (hk : k ≤ n) {x : Fin n → α} (h : IsSpread k f K a x) :
    a ≤ minScore hk f x :=
  Finset.le_inf' _ _ fun σ _ => h.2 σ

theorem continuous_minScore [TopologicalSpace α] (hk : k ≤ n) (hf : Continuous f) :
    Continuous (minScore hk f : (Fin n → α) → ℝ) := by
  unfold minScore
  refine Continuous.finset_inf'_apply _ fun σ _ => ?_
  exact hf.comp (continuous_pi fun i => continuous_apply (σ i))

/-- **The optimum exists**: for `k ≤ n`, a nonempty compact `K` and a
continuous score, some configuration attains the largest least score. -/
theorem exists_optimal [TopologicalSpace α] (hk : k ≤ n) (hf : Continuous f) (hc : IsCompact K)
    (hne : K.Nonempty) :
    ∃ a, (∃ x : Fin n → α, IsSpread k f K a x) ∧
      ∀ b (y : Fin n → α), IsSpread k f K b y → b ≤ a := by
  let S : Set (Fin n → α) := univ.pi fun _ => K
  have hS : IsCompact S := isCompact_univ_pi fun _ => hc
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn ⟨fun _ => p, fun _ _ => hp⟩
    (continuous_minScore hk hf).continuousOn
  have hxK : ∀ i, x i ∈ K := fun i => hx i (mem_univ _)
  exact ⟨minScore hk f x, ⟨x, isSpread_minScore hk hxK⟩,
    fun b y hy => (le_minScore hk hy).trans (hmax fun i _ => hy.1 i)⟩

/-- An embedding of `Fin 3` from three distinct indices. -/
def emb3 {n : ℕ} (i j l : Fin n) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) : Fin 3 ↪ Fin n :=
  ⟨![i, j, l], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

/-- **The triple theory is the case `k = 3`**, for any score. -/
theorem isSpread3_iff (g : α → α → α → ℝ) (x : Fin n → α) :
    IsSpread3 g K a x ↔ IsSpread 3 (fun y => g (y 0) (y 1) (y 2)) K a x := by
  constructor
  · rintro ⟨hK, h⟩
    refine ⟨hK, fun σ => ?_⟩
    exact h (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide))
  · rintro ⟨hK, h⟩
    refine ⟨hK, fun i j l hij hjl hil => ?_⟩
    exact h (emb3 i j l hij hjl hil)

/-! ## Separation -/

section Metric

variable [PseudoMetricSpace α]

/-- Points in `K`, pairwise at distance at least `δ`. -/
def IsSep (K : Set α) (δ : ℝ) {n : ℕ} (x : Fin n → α) : Prop :=
  (∀ i, x i ∈ K) ∧ ∀ i j, i ≠ j → δ ≤ dist (x i) (x j)

/-- An embedding of `Fin 2` from two distinct indices. -/
def emb2 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i, j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

/-- Separation is the pair score `dist`. -/
theorem isSep_iff_isSpread {δ : ℝ} (x : Fin n → α) :
    IsSep K δ x ↔ IsSpread 2 (fun y => dist (y 0) (y 1)) K δ x := by
  constructor
  · rintro ⟨hK, h⟩
    exact ⟨hK, fun σ => h (σ 0) (σ 1) (σ.injective.ne (by decide))⟩
  · rintro ⟨hK, h⟩
    exact ⟨hK, fun i j hij => h (emb2 i j hij)⟩

variable {δ : ℝ}

theorem IsSep.injective {x : Fin n → α} (h : IsSep K δ x) (hδ : 0 < δ) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have := h.2 i j hne
  rw [hij, dist_self] at this
  linarith

/-- The separated configurations exist with an optimum. -/
theorem exists_optimal_sep (hn : 2 ≤ n) (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ δ, (∃ x : Fin n → α, IsSep K δ x) ∧ ∀ ε (y : Fin n → α), IsSep K ε y → ε ≤ δ := by
  obtain ⟨δ, ⟨x, hx⟩, hmax⟩ := exists_optimal (f := fun y : Fin 2 → α => dist (y 0) (y 1)) hn
    (by fun_prop) hc hne
  exact ⟨δ, ⟨x, (isSep_iff_isSpread x).2 hx⟩, fun ε y hy => hmax ε y ((isSep_iff_isSpread y).1 hy)⟩

/-- **Pigeonhole against coverings.** If `K` is covered by `m < n` closed balls
of radius `r`, two of any `n` points of `K` are at distance at most `2 r`. -/
theorem IsSep.le_of_cover {m : ℕ} {x : Fin n → α} (h : IsSep K δ x) (c : Fin m → α) {r : ℝ}
    (hcov : K ⊆ ⋃ j, closedBall (c j) r) (hmn : m < n) : δ ≤ 2 * r := by
  have hj : ∀ i, ∃ j, x i ∈ closedBall (c j) r := fun i => mem_iUnion.mp (hcov (h.1 i))
  choose g hg using hj
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hmn)
  have h1 := hg i
  have h2 := hg i'
  rw [heq, mem_closedBall] at h1
  rw [mem_closedBall] at h2
  calc δ ≤ dist (x i) (x i') := h.2 i i' hne
    _ ≤ dist (x i) (c (g i')) + dist (c (g i')) (x i') := dist_triangle _ _ _
    _ ≤ r + r := by rw [dist_comm (c _)]; exact add_le_add h1 h2
    _ = 2 * r := by ring

/-- **The optimum tends to zero in a compact set**: for every `ε > 0`, beyond
some `N`, no `n ≥ N` points of `K` are more than `ε`-separated. -/
theorem IsSep.eventually_le (hc : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ (x : Fin n → α) δ, IsSep K δ x → δ ≤ ε := by
  obtain ⟨t, -, ht, hcov⟩ := hc.finite_cover_balls (e := ε / 2) (by linarith)
  let m := ht.toFinset.card
  let c : Fin m → α := fun j => (ht.toFinset.equivFin.symm j).1
  refine ⟨m + 1, fun n hn x δ hx => ?_⟩
  have hcov' : K ⊆ ⋃ j, closedBall (c j) (ε / 2) := by
    intro p hp
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.mp (hcov hp)
    let j := ht.toFinset.equivFin ⟨y, ht.mem_toFinset.mpr hy⟩
    refine mem_iUnion.mpr ⟨j, ?_⟩
    have : c j = y := by simp [c, j]
    rw [this]
    exact ball_subset_closedBall hpy
  have := hx.le_of_cover c hcov' (by omega)
  linarith

/-- **Adding a point**: a point of `K` at distance at least `δ` from every
point keeps the configuration separated. -/
theorem IsSep.snoc {x : Fin n → α} (h : IsSep K δ x) {p : α} (hp : p ∈ K)
    (hd : ∀ i, δ ≤ dist p (x i)) : IsSep K δ (Fin.snoc (α := fun _ => α) x p) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hp
    · simpa using h.1 i
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using hd j
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [dist_comm] using hd i
      | cast j =>
        simpa using h.2 i j fun e => hij (by rw [e])

/-- **A maximal separated configuration covers**: if no point of `K` can be
added, every point of `K` is within `δ` of a point of the configuration. -/
theorem IsSep.cover_of_maximal {x : Fin n → α} (h : IsSep K δ x)
    (hmax : ¬ ∃ y : Fin (n + 1) → α, IsSep K δ y) : ∀ p ∈ K, ∃ i, dist p (x i) < δ := by
  intro p hp
  by_contra hno
  push Not at hno
  exact hmax ⟨_, h.snoc hp hno⟩

/-- **Packing numbers bound covering numbers.** If no `n + 1` points of `K` are
`δ`-separated, then some `m ≤ n` points of `K` cover it by open balls of radius
`δ`. -/
theorem exists_cover_of_not_isSep (hno : ¬ ∃ y : Fin (n + 1) → α, IsSep K δ y) :
    ∃ m ≤ n, ∃ x : Fin m → α, (∀ i, x i ∈ K) ∧ ∀ p ∈ K, ∃ i, dist p (x i) < δ := by
  classical
  have hex : ∃ m, ¬ ∃ y : Fin (m + 1) → α, IsSep K δ y := ⟨n, hno⟩
  let m := Nat.find hex
  have hm : ¬ ∃ y : Fin (m + 1) → α, IsSep K δ y := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex hno
  have hP : ∃ y : Fin m → α, IsSep K δ y := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · have := Nat.find_min hex (m := m - 1) (by omega)
      push Not at this
      obtain ⟨y, hy⟩ := this
      have e : m - 1 + 1 = m := by omega
      exact e ▸ ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hP
  exact ⟨m, hmn, x, hx.1, hx.cover_of_maximal hm⟩

/-- An isometry carrying `K` into `L` keeps separation. -/
theorem IsSep.isometry {β : Type*} [PseudoMetricSpace β] {g : α → β} (hg : Isometry g)
    {L : Set β} (hKL : ∀ p ∈ K, g p ∈ L) {x : Fin n → α} (h : IsSep K δ x) :
    IsSep L δ (g ∘ x) :=
  ⟨fun i => hKL _ (h.1 i), fun i j hij => by simpa [hg.dist_eq] using h.2 i j hij⟩

end Metric

/-- **Scaling**: multiplying by `c` scales the separation by `|c|`. -/
theorem IsSep.smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {δ : ℝ}
    {x : Fin n → E} (h : IsSep K δ x) (c : ℝ) : IsSep (c • K) (|c| * δ) (c • x) := by
  refine ⟨fun i => smul_mem_smul_set (h.1 i), fun i j hij => ?_⟩
  simp only [Pi.smul_apply, dist_smul₀, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.2 i j hij) (abs_nonneg c)

end ComputationalGeometry
