import LeanComputationalGeometry.Point
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Maximin problems on finite configurations

`n` points of a region `K` of a topological space, scored by the least value
of a function `f` over the triples of distinct indices: the Heilbronn problem
is `f = area`. (Pairs, for distance problems, follow the same pattern; they
are not set up here until a problem needs them.)

- `IsSpread3 f K a x`: all points in `K`, every triple scores at least `a`.
- `isSpread3_comp_perm`: relabelling the points changes nothing, for `f`
  symmetric in its arguments.
- `IsSpread3.of_succ`: deleting a point keeps the bound, so the optimum does
  not increase with `n`.
- `IsSpread3.map`: a map of the space that keeps `K` and the score keeps the bound.
- `exists_optimal3`: for `n ≥ 3`, a nonempty compact `K` and continuous `f`,
  some configuration attains the optimum.
-/

namespace ComputationalGeometry

open Set

variable {α : Type*}

/-- All points in `K`, and every triple of distinct indices scores at least `a`. -/
def IsSpread3 {n : ℕ} (f : α → α → α → ℝ) (K : Set α) (a : ℝ) (x : Fin n → α) : Prop :=
  (∀ i, x i ∈ K) ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → a ≤ f (x i) (x j) (x k)

/-- `f` does not depend on the order of its arguments. -/
def Symmetric3 (f : α → α → α → ℝ) : Prop :=
  (∀ p q r, f q p r = f p q r) ∧ ∀ p q r, f p r q = f p q r

theorem isSpread3_comp_perm {n : ℕ} {f : α → α → α → ℝ} {K : Set α} {a : ℝ} (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) : IsSpread3 f K a (x ∘ σ) ↔ IsSpread3 f K a x := by
  constructor
  · rintro ⟨hK, hb⟩
    refine ⟨fun i => by simpa using hK (σ.symm i), fun i j k hij hjk hik => ?_⟩
    simpa using hb (σ.symm i) (σ.symm j) (σ.symm k) (by simpa using hij) (by simpa using hjk)
      (by simpa using hik)
  · rintro ⟨hK, hb⟩
    exact ⟨fun i => hK (σ i), fun i j k hij hjk hik =>
      hb (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)⟩

/-- Deleting the last point keeps the bound. -/
theorem IsSpread3.of_succ {n : ℕ} {f : α → α → α → ℝ} {K : Set α} {a : ℝ} {x : Fin (n + 1) → α}
    (h : IsSpread3 f K a x) : IsSpread3 f K a (x ∘ Fin.castSucc) :=
  ⟨fun _ => h.1 _, fun _ _ _ hij hjk hik =>
    h.2 _ _ _ (Fin.castSucc_injective n |>.ne hij) (Fin.castSucc_injective n |>.ne hjk)
      (Fin.castSucc_injective n |>.ne hik)⟩

/-- A map that keeps `K` and the score keeps the bound. -/
theorem IsSpread3.map {n : ℕ} {f : α → α → α → ℝ} {K : Set α} {a : ℝ} {x : Fin n → α}
    (g : α → α) (hK : ∀ p ∈ K, g p ∈ K) (hf : ∀ p q r, f (g p) (g q) (g r) = f p q r)
    (h : IsSpread3 f K a x) : IsSpread3 f K a (g ∘ x) :=
  ⟨fun i => hK _ (h.1 i), fun i j k hij hjk hik => by simpa [hf] using h.2 i j k hij hjk hik⟩

/-- The distinct triples of indices. -/
def triples3 (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2

theorem triples3_nonempty {n : ℕ} (hn : 3 ≤ n) : (triples3 n).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [triples3, Fin.ext_iff]⟩

/-- The least score over the distinct triples. -/
noncomputable def minScore3 {n : ℕ} (hn : 3 ≤ n) (f : α → α → α → ℝ) (x : Fin n → α) : ℝ :=
  (triples3 n).inf' (triples3_nonempty hn) fun t => f (x t.1) (x t.2.1) (x t.2.2)

theorem isSpread3_minScore3 {n : ℕ} (hn : 3 ≤ n) (f : α → α → α → ℝ) {K : Set α}
    {x : Fin n → α} (hK : ∀ i, x i ∈ K) : IsSpread3 f K (minScore3 hn f x) x :=
  ⟨hK, fun i j k hij hjk hik =>
    Finset.inf'_le _ (b := (i, j, k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk, hik⟩)⟩

theorem le_minScore3 {n : ℕ} (hn : 3 ≤ n) {f : α → α → α → ℝ} {K : Set α} {b : ℝ}
    {x : Fin n → α} (h : IsSpread3 f K b x) : b ≤ minScore3 hn f x :=
  Finset.le_inf' _ _ fun t ht => by
    simp only [triples3, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact h.2 _ _ _ ht.1 ht.2.1 ht.2.2

variable [TopologicalSpace α]

theorem continuous_minScore3 {n : ℕ} (hn : 3 ≤ n) {f : α → α → α → ℝ}
    (hf : Continuous fun p : α × α × α => f p.1 p.2.1 p.2.2) :
    Continuous (minScore3 hn f : (Fin n → α) → ℝ) := by
  unfold minScore3
  refine Continuous.finset_inf'_apply _ fun t _ => ?_
  show Continuous ((fun p : α × α × α => f p.1 p.2.1 p.2.2) ∘ fun x : Fin n → α => (x t.1, x t.2.1, x t.2.2))
  exact hf.comp ((continuous_apply t.1).prodMk ((continuous_apply t.2.1).prodMk
    (continuous_apply t.2.2)))

/-- **The optimum exists.** For `n ≥ 3` points of a nonempty compact `K` and a
continuous score, some configuration attains the largest least score: there is
`a`, attained, that bounds every configuration's least score. -/
theorem exists_optimal3 {n : ℕ} (hn : 3 ≤ n) {f : α → α → α → ℝ}
    (hf : Continuous fun p : α × α × α => f p.1 p.2.1 p.2.2) {K : Set α} (hc : IsCompact K)
    (hne : K.Nonempty) :
    ∃ a, (∃ x : Fin n → α, IsSpread3 f K a x) ∧ ∀ b (y : Fin n → α), IsSpread3 f K b y → b ≤ a := by
  let S : Set (Fin n → α) := univ.pi fun _ => K
  have hS : IsCompact S := isCompact_univ_pi fun _ => hc
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn ⟨fun _ => p, fun _ _ => hp⟩
    (continuous_minScore3 hn hf).continuousOn
  have hxK : ∀ i, x i ∈ K := fun i => hx i (mem_univ _)
  exact ⟨minScore3 hn f x, ⟨x, isSpread3_minScore3 hn f hxK⟩,
    fun b y hy => (le_minScore3 hn hy).trans (hmax fun i _ => hy.1 i)⟩

end ComputationalGeometry
