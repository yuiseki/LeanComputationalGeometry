import LeanComputationalGeometry.Extremal.Packing.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! # Compact extremal separation

The maximal minimum separation of `n` points in a compact nonempty region is
already provided by `exists_optimal_sep`. This file packages that result as a
region-and-cardinality indexed value and records its basic order properties.
-/

namespace ComputationalGeometry

variable {α : Type*} [PseudoMetricSpace α]

/-- The maximum pairwise separation attainable by `n ≥ 2` points in a compact
nonempty region. -/
noncomputable def maxSeparation (K : Set α) (n : ℕ) (hn : 2 ≤ n)
    (hK : IsCompact K) (hne : K.Nonempty) : ℝ :=
  Classical.choose (exists_optimal_sep hn hK hne)

theorem maxSeparation_spec {K : Set α} {n : ℕ} (hn : 2 ≤ n)
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x : Fin n → α, IsSep K
      (maxSeparation (K := K) (n := n) (hn := hn) (hK := hK) (hne := hne)) x ∧
      ∀ δ (y : Fin n → α), IsSep K δ y →
        δ ≤ maxSeparation (K := K) (n := n) (hn := hn) (hK := hK) (hne := hne) := by
  obtain ⟨⟨x, hx⟩, hmax⟩ := Classical.choose_spec (exists_optimal_sep hn hK hne)
  exact ⟨x, hx, hmax⟩

theorem maxSeparation_nonneg {K : Set α} {n : ℕ} (hn : 2 ≤ n)
    (hK : IsCompact K) (hne : K.Nonempty) :
    0 ≤ maxSeparation (K := K) (n := n) hn hK hne := by
  obtain ⟨x, hx, hmax⟩ := maxSeparation_spec hn hK hne
  obtain ⟨p, hp⟩ := hne
  have hzero : IsSep K 0 (fun _ : Fin n => p) :=
    ⟨fun _ => hp, fun _ _ _ => dist_nonneg⟩
  exact hmax 0 _ hzero

/-- If the region contains `n` distinct points, their optimal minimum
separation is positive. This uses the finite minimum already defined by the
general configuration theory. -/
theorem maxSeparation_pos_of_exists_injective [T0Space α] {K : Set α} {n : ℕ}
    (hn : 2 ≤ n) (hK : IsCompact K) (hne : K.Nonempty)
    (hex : ∃ x : Fin n → α, Function.Injective x ∧ ∀ i, x i ∈ K) :
    0 < maxSeparation (K := K) (n := n) hn hK hne := by
  obtain ⟨x, hinj, hxK⟩ := hex
  let d := minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x
  have hd : 0 < d := by
    dsimp [d, minScore]
    apply (Finset.lt_inf'_iff (embeddings_nonempty hn)).mpr
    intro σ hσ
    apply (@dist_pos α (MetricSpace.ofT0PseudoMetricSpace α)).mpr
    exact fun heq => (by decide : (0 : Fin 2) ≠ 1) (σ.injective (hinj heq))
  have hsep : IsSep K d x := by
    apply (isSep_iff_isSpread x).2
    exact isSpread_minScore hn hxK
  obtain ⟨y, hy, hmax⟩ := maxSeparation_spec hn hK hne
  exact lt_of_lt_of_le hd (hmax d x hsep)

theorem maxSeparation_antitone {K : Set α} {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hnm : n ≤ m) (hK : IsCompact K) (hne : K.Nonempty) :
    maxSeparation (K := K) (n := m) hm hK hne ≤
      maxSeparation (K := K) (n := n) hn hK hne := by
  obtain ⟨x, hx, -⟩ := maxSeparation_spec hm hK hne
  obtain ⟨y, hy, hmax⟩ := maxSeparation_spec hn hK hne
  apply hmax _ _
  refine ⟨fun i => hx.1 (Fin.castLEEmb hnm i), fun i j hij => ?_⟩
  exact hx.2 _ _ (fun heq => hij ((Fin.castLEEmb hnm).injective heq))

theorem maxSeparation_mono_set {K L : Set α} {n : ℕ} (hn : 2 ≤ n)
    (hK : IsCompact K) (hne : K.Nonempty) (hKL : K ⊆ L)
    (hL : IsCompact L) (hneL : L.Nonempty) :
    maxSeparation (K := K) (n := n) hn hK hne ≤
      maxSeparation (K := L) (n := n) hn hL hneL := by
  obtain ⟨x, hx, -⟩ := maxSeparation_spec hn hK hne
  obtain ⟨y, hy, hmax⟩ := maxSeparation_spec hn hL hneL
  apply hmax _ _
  exact ⟨fun i => hKL (hx.1 i), hx.2⟩

theorem maxSeparation_isometryEquiv {β : Type*} [PseudoMetricSpace β]
    {K : Set α} {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K) (hne : K.Nonempty)
    (e : α ≃ᵢ β) :
    maxSeparation (K := e '' K) (n := n) hn (hK.image e.continuous) (hne.image e) =
      maxSeparation (K := K) (n := n) hn hK hne := by
  apply le_antisymm
  · obtain ⟨x, hx, -⟩ := maxSeparation_spec hn (hK.image e.continuous) (hne.image e)
    obtain ⟨y, hy, hmax⟩ := maxSeparation_spec hn hK hne
    apply hmax _ _
    exact hx.isometry e.symm.isometry (by
      intro p hp
      obtain ⟨q, hq, hqp⟩ := hp
      rw [← hqp]
      simpa using hq)
  · obtain ⟨x, hx, -⟩ := maxSeparation_spec hn hK hne
    obtain ⟨y, hy, hmax⟩ := maxSeparation_spec hn (hK.image e.continuous) (hne.image e)
    apply hmax _ _
    exact hx.isometry e.isometry (by
      intro p hp
      exact ⟨p, hp, rfl⟩)

end ComputationalGeometry
