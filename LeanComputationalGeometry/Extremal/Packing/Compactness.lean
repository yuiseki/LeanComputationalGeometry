import LeanComputationalGeometry.Extremal.Packing.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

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

end ComputationalGeometry

namespace ComputationalGeometry

variable {α : Type*}

open Pointwise

/-- Positive dilations scale the optimal minimum separation by the same factor. -/
theorem maxSeparation_smul [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K) (hne : K.Nonempty)
    (c : ℝ) (hc : 0 < c) :
    maxSeparation (K := c • K) (n := n) hn (hK.image (continuous_const_smul c))
      (hne.image (c • ·)) = c * maxSeparation (K := K) (n := n) hn hK hne := by
  let hK' : IsCompact (c • K) := hK.image (continuous_const_smul c)
  let hne' : (c • K).Nonempty := hne.image (c • ·)
  have hforward : c * maxSeparation (K := K) (n := n) hn hK hne ≤
      maxSeparation (K := c • K) (n := n) hn hK' hne' := by
    obtain ⟨x, hx, hmax⟩ := maxSeparation_spec hn hK hne
    have hs := hx.smul c
    obtain ⟨_, _, hmax'⟩ := maxSeparation_spec hn hK' hne'
    have hs' : IsSep (c • K) (c * maxSeparation (K := K) (n := n) hn hK hne) (c • x) := by
      simpa [abs_of_pos hc] using hs
    exact hmax' _ _ hs'
  have hback : maxSeparation (K := c • K) (n := n) hn hK' hne' ≤
      c * maxSeparation (K := K) (n := n) hn hK hne := by
    obtain ⟨x, hx, hmax⟩ := maxSeparation_spec hn hK' hne'
    have hs := hx.smul c⁻¹
    have hscaledSet : c⁻¹ • (c • K) = K := by
      ext z
      simp only [Set.mem_smul_set]
      constructor
      · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
        simpa [smul_smul, hc.ne'] using hw
      · intro hz
        exact ⟨c • z, ⟨z, hz, rfl⟩, by simp [smul_smul, hc.ne']⟩
    rw [hscaledSet] at hs
    obtain ⟨_, _, hmax'⟩ := maxSeparation_spec hn hK hne
    have hle := hmax' (|c⁻¹| * maxSeparation (K := c • K) (n := n) hn hK' hne')
      (c⁻¹ • x) hs
    rw [abs_of_pos (inv_pos.mpr hc)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hc.le
    have hcancel : c * (c⁻¹ * maxSeparation (K := c • K) (n := n) hn hK' hne') =
        maxSeparation (K := c • K) (n := n) hn hK' hne' := by
      field_simp [hc.ne']
    rw [hcancel] at hmul
    exact hmul
  exact le_antisymm hback hforward

/-- A positive dilation of a compact region admits an `n`-point configuration
with separation at least `δ` exactly when `δ` is at most the dilated optimal
separation of the original region. This is the general bridge from a
fixed-region maximin problem to packing at a prescribed scale. -/
theorem exists_isSep_smul_iff [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K) (hne : K.Nonempty)
    {c δ : ℝ} (hc : 0 < c) :
    (∃ x : Fin n → α, IsSep (c • K) δ x) ↔
      δ ≤ c * maxSeparation (K := K) (n := n) hn hK hne := by
  let hK' : IsCompact (c • K) := hK.image (continuous_const_smul c)
  let hne' : (c • K).Nonempty := hne.image (c • ·)
  rw [← maxSeparation_smul hn hK hne c hc]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨_, _, hmax⟩ := maxSeparation_spec hn hK' hne'
    exact hmax δ x hx
  · intro hδ
    obtain ⟨x, hx, _⟩ := maxSeparation_spec hn hK' hne'
    exact ⟨x, hx.1, fun i j hij => hδ.trans (hx.2 i j hij)⟩

end ComputationalGeometry

namespace ComputationalGeometry

variable {α : Type*}

/-- A configuration's limiting equal-ball radius: the minimum of its distance
to the region boundary and half its minimum pairwise separation. -/
noncomputable def packingClearance [PseudoMetricSpace α] (K : Set α) {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n → α) : ℝ := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact min
    (Finset.univ.inf' Finset.univ_nonempty fun i => Metric.infDist (x i) Kᶜ)
    (minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x / 2)

theorem continuous_packingClearance [PseudoMetricSpace α] {K : Set α} {n : ℕ}
    (hn : 2 ≤ n) :
    Continuous (packingClearance K hn : (Fin n → α) → ℝ) := by
  have hnfin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hidx : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr hnfin
  change Continuous (fun x => min
    (Finset.univ.inf' hidx fun i => Metric.infDist (x i) Kᶜ)
    (minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x / 2))
  apply Continuous.min
  · refine Continuous.finset_inf'_apply hidx fun i _ => ?_
    exact (Metric.continuous_infDist_pt Kᶜ).comp (continuous_apply i)
  · exact (continuous_minScore hn (by fun_prop)).div_const 2

/-- For centers already in a closed region with nonempty complement, packing
feasibility is exactly the radius being below the configuration's clearance.
The boundary term uses `infDist` and Mathlib's closed-ball-to-closure lemma. -/
theorem isBallPacking_iff_le_packingClearance [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} {n : ℕ} {r : ℝ} {x : Fin n → α} (hn : 2 ≤ n)
    (hK : IsClosed K) (hcomp : Kᶜ.Nonempty) (hxK : ∀ i, x i ∈ K) :
    IsBallPacking K r x ↔ 0 ≤ r ∧ r ≤ packingClearance K hn x := by
  have hidx : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  constructor
  · intro h
    have hcenter : ∀ i, r ≤ Metric.infDist (x i) Kᶜ := by
      intro i
      apply (Metric.le_infDist hcomp).2
      intro z hz
      by_contra hnot
      have hzr : dist (x i) z < r := lt_of_not_ge hnot
      exact hz (h.2.1 i (Metric.mem_closedBall.mpr (by simpa [dist_comm] using hzr.le)))
    have hcenterMin : r ≤
        Finset.univ.inf' hidx (fun i => Metric.infDist (x i) Kᶜ) :=
      Finset.le_inf' _ _ fun i _ => hcenter i
    have hsep : IsSep K (2 * r) x := by
      have hs := (isBallPacking_iff_isSep (K := K) (r := r) (x := x)).mp h
      exact ⟨hxK, hs.2.2⟩
    have hpair : 2 * r ≤ minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x :=
      le_minScore hn ((isSep_iff_isSpread x).1 hsep)
    have hpairMin : r ≤
        minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x / 2 := by
      linarith
    exact ⟨h.1, le_min hcenterMin hpairMin⟩
  · rintro ⟨hr, hrscore⟩
    have hrcenter : r ≤
        Finset.univ.inf' hidx (fun i => Metric.infDist (x i) Kᶜ) :=
      (le_min_iff.mp hrscore).1
    have hrpair : r ≤
        minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x / 2 :=
      (le_min_iff.mp hrscore).2
    refine ⟨hr, ?_, ?_⟩
    · intro i z hz
      have hri : r ≤ Metric.infDist (x i) Kᶜ :=
        hrcenter.trans (Finset.inf'_le _ (Finset.mem_univ i))
      have hzcl : z ∈ closure K := by
        apply Metric.closedBall_infDist_compl_subset_closure (hxK i)
        exact Metric.mem_closedBall.mpr (le_trans (Metric.mem_closedBall.mp hz) hri)
      simpa [hK.closure_eq] using hzcl
    · intro i j hij
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        apply (disjoint_ball_ball_iff hrpos hrpos).2
        have hpair' : 2 * r ≤ minScore hn
            (fun y : Fin 2 → α => dist (y 0) (y 1)) x := by linarith
        have hσ : minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x ≤
            dist (x i) (x j) := by
          calc
            minScore hn (fun y : Fin 2 → α => dist (y 0) (y 1)) x ≤
                dist (x (emb2 i j hij 0)) (x (emb2 i j hij 1)) := by
              unfold minScore
              exact Finset.inf'_le _ (Finset.mem_univ (emb2 i j hij))
            _ = dist (x i) (x j) := by
              have h0 : emb2 i j hij 0 = i := by rfl
              have h1 : emb2 i j hij 1 = j := by rfl
              rw [h0, h1]
        linarith

/-- In a compact region with nonempty complement, a maximum feasible equal-ball
radius is attained for every `n ≥ 2`. The optimization is over the compact
space of centers; `packingClearance` is its continuous objective. -/
theorem exists_optimal_ballPacking [NormedAddCommGroup α] [NormedSpace ℝ α]
    (K : Set α) {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K)
    (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty) :
    ∃ r, ∃ x : Fin n → α, IsBallPacking K r x ∧
      ∀ s (y : Fin n → α), IsBallPacking K s y → s ≤ r := by
  let S : Set (Fin n → α) := Set.univ.pi fun _ => K
  have hS : IsCompact S := by simpa [S] using isCompact_univ_pi fun _ => hK
  obtain ⟨p, hp⟩ := hne
  have hpS : S.Nonempty := ⟨fun _ : Fin n => p, fun _ _ => hp⟩
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hpS
    (continuous_packingClearance (K := K) hn).continuousOn
  let r := packingClearance K hn x
  have hnonneg (y : Fin n → α) : 0 ≤ packingClearance K hn y := by
    unfold packingClearance
    apply le_min
    · exact Finset.le_inf' _ _ fun i _ => Metric.infDist_nonneg
    · apply div_nonneg _ (by norm_num)
      unfold minScore
      exact Finset.le_inf' _ _ fun σ _ => dist_nonneg
  have hxK : ∀ i, x i ∈ K := fun i => hx i (Set.mem_univ _)
  have hpack : IsBallPacking K r x := by
    apply (isBallPacking_iff_le_packingClearance hn hK.isClosed hcomp hxK).2
    exact ⟨hnonneg x, le_rfl⟩
  refine ⟨r, x, hpack, fun s y hy => ?_⟩
  have hyK : ∀ i, y i ∈ K := fun i =>
    (hy.2.1 i) (Metric.mem_closedBall.mpr (by simpa using hy.1))
  have hsy : s ≤ packingClearance K hn y :=
    (isBallPacking_iff_le_packingClearance hn hK.isClosed hcomp hyK).1 hy |>.2
  have hmaxy := hmax (fun i _ => hyK i)
  exact hsy.trans (by simpa [r] using hmaxy)

/-- The feasible radius-configuration pairs for `n` equal balls in `K`.
Centers are recorded as a configuration in the ambient space, with center
membership included explicitly. -/
def feasiblePackingData [PseudoMetricSpace α] (K : Set α) {n : ℕ}
    (hn : 2 ≤ n) : Set (ℝ × (Fin n → α)) :=
  {p | 0 ≤ p.1} ∩ {p | p.1 ≤ packingClearance K hn p.2} ∩
    ⋂ i : Fin n, {p | p.2 i ∈ K}

theorem isClosed_feasiblePackingData [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} {n : ℕ} (hn : 2 ≤ n) (hK : IsClosed K) :
    IsClosed (feasiblePackingData K hn) := by
  have hnonneg : IsClosed {p : ℝ × (Fin n → α) | 0 ≤ p.1} :=
    isClosed_Ici.preimage continuous_fst
  have hscore : Continuous (fun p : ℝ × (Fin n → α) => packingClearance K hn p.2) :=
    (continuous_packingClearance (K := K) hn).comp continuous_snd
  have hle : IsClosed
      {p : ℝ × (Fin n → α) | p.1 ≤ packingClearance K hn p.2} :=
    isClosed_le continuous_fst hscore
  have hcenters : IsClosed (⋂ i : Fin n, {p : ℝ × (Fin n → α) | p.2 i ∈ K}) :=
    isClosed_iInter fun i => hK.preimage ((continuous_apply i).comp continuous_snd)
  unfold feasiblePackingData
  exact (hnonneg.inter hle).inter hcenters

/-- The feasible radius-configuration set is compact. The attained maximum
from `exists_optimal_ballPacking` bounds the radius coordinate, while compactness
of `K^n` bounds the center coordinates. -/
theorem isCompact_feasiblePackingData [NormedAddCommGroup α] [NormedSpace ℝ α]
    (K : Set α) {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K)
    (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty) :
    IsCompact (feasiblePackingData K hn) := by
  obtain ⟨R, x, hpack, hmax⟩ := exists_optimal_ballPacking K hn hK hne hcomp
  let S : Set (Fin n → α) := Set.univ.pi fun _ => K
  have hS : IsCompact S := by simpa [S] using isCompact_univ_pi fun _ => hK
  have hbox : IsCompact (Set.Icc (0 : ℝ) R ×ˢ S) := isCompact_Icc.prod hS
  apply hbox.of_isClosed_subset (isClosed_feasiblePackingData hn hK.isClosed)
  intro p hp
  rcases hp with ⟨hpRest, hpK⟩
  rcases hpRest with ⟨hp0, hpScore⟩
  have hpKi : ∀ i, p.2 i ∈ K := fun i => Set.mem_iInter.mp hpK i
  have hfeas : IsBallPacking K p.1 p.2 :=
    (isBallPacking_iff_le_packingClearance hn hK.isClosed hcomp hpKi).2 ⟨hp0, hpScore⟩
  have hpUpper := hmax p.1 p.2 hfeas
  exact ⟨Set.mem_Icc.mpr ⟨hp0, hpUpper⟩, fun i _ => hpKi i⟩

/-- The empty configuration is feasible for every nonnegative radius. -/
theorem exists_ballPacking_fin_zero [PseudoMetricSpace α] (K : Set α) {r : ℝ}
    (hr : 0 ≤ r) : ∃ x : Fin 0 → α, IsBallPacking K r x := by
  refine ⟨Fin.elim0, ?_⟩
  simp [IsBallPacking, hr]

/-- There is no finite maximum radius for zero balls: every larger nonnegative
radius is feasible. -/
theorem no_optimal_ballPacking_fin_zero [PseudoMetricSpace α] (K : Set α) :
    ¬ ∃ r, ∃ x : Fin 0 → α, IsBallPacking K r x ∧
      ∀ s (y : Fin 0 → α), IsBallPacking K s y → s ≤ r := by
  rintro ⟨r, x, hpack, hmax⟩
  have hr : 0 ≤ r + 1 := by linarith [hpack.1]
  have hplus : IsBallPacking K (r + 1) (Fin.elim0) := by
    simp [IsBallPacking, hr]
  have := hmax (r + 1) _ hplus
  linarith

/-- The one-center clearance from the region boundary. -/
noncomputable def oneBallClearance [PseudoMetricSpace α] (K : Set α)
    (x : α) : ℝ := Metric.infDist x Kᶜ

theorem continuous_oneBallClearance [PseudoMetricSpace α] {K : Set α} :
    Continuous (oneBallClearance K) := Metric.continuous_infDist_pt Kᶜ

/-- For a center in a closed region with nonempty complement, a single ball is
feasible exactly up to its distance from the complement. -/
theorem isBallPacking_fin_one_iff_le_clearance [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} {r : ℝ} {x : Fin 1 → α} (hK : IsClosed K)
    (hcomp : Kᶜ.Nonempty) (hxK : x 0 ∈ K) :
    IsBallPacking K r x ↔ 0 ≤ r ∧ r ≤ oneBallClearance K (x 0) := by
  constructor
  · intro h
    have hclear : r ≤ Metric.infDist (x 0) Kᶜ := by
      apply (Metric.le_infDist hcomp).2
      intro z hz
      by_contra hnot
      have hzr : dist (x 0) z < r := lt_of_not_ge hnot
      exact hz (h.2.1 0 (Metric.mem_closedBall.mpr (by simpa [dist_comm] using hzr.le)))
    exact ⟨h.1, hclear⟩
  · rintro ⟨hr, hclear⟩
    refine ⟨hr, ?_, ?_⟩
    · intro i z hz
      have hi : i = 0 := Subsingleton.elim _ _
      have hzcl : z ∈ closure K := by
        apply Metric.closedBall_infDist_compl_subset_closure hxK
        exact Metric.mem_closedBall.mpr (le_trans (Metric.mem_closedBall.mp (by simpa [hi] using hz)) hclear)
      simpa [hK.closure_eq] using hzcl
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim

/-- A single equal-radius ball has an attained maximum radius in a compact
closed region with nonempty complement. -/
theorem exists_optimal_ballPacking_fin_one [NormedAddCommGroup α] [NormedSpace ℝ α]
    (K : Set α) (hK : IsCompact K) (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty) :
    ∃ r, ∃ x : Fin 1 → α, IsBallPacking K r x ∧
      ∀ s (y : Fin 1 → α), IsBallPacking K s y → s ≤ r := by
  let S : Set (Fin 1 → α) := Set.univ.pi fun _ => K
  have hS : IsCompact S := by simpa [S] using isCompact_univ_pi fun _ => hK
  obtain ⟨p, hp⟩ := hne
  have hpS : S.Nonempty := ⟨fun _ => p, fun _ _ => hp⟩
  have hcont : Continuous (fun x : Fin 1 → α => oneBallClearance K (x 0)) := by
    exact (continuous_oneBallClearance (K := K)).comp (continuous_apply 0)
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hpS hcont.continuousOn
  let r := oneBallClearance K (x 0)
  have hxK : x 0 ∈ K := hx 0 (Set.mem_univ _)
  have hpack : IsBallPacking K r x := by
    apply (isBallPacking_fin_one_iff_le_clearance hK.isClosed hcomp hxK).2
    exact ⟨Metric.infDist_nonneg, le_rfl⟩
  refine ⟨r, x, hpack, fun s y hy => ?_⟩
  have hyK : y 0 ∈ K := hy.2.1 0 (Metric.mem_closedBall.mpr (by simpa using hy.1))
  have hs : s ≤ oneBallClearance K (y 0) :=
    (isBallPacking_fin_one_iff_le_clearance hK.isClosed hcomp hyK).1 hy |>.2
  have hyS : y ∈ S := fun i _ => by
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using hyK
  have hmaxy := hmax hyS
  exact hs.trans (by simpa [r] using hmaxy)

variable {α : Type*} [PseudoMetricSpace α]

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
