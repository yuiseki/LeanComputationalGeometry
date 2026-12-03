import LeanComputationalGeometry.Extremal.Packing.Compactness
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-! # Minimum container scale

For a compact shape, a positive attained packing radius determines the least
positive homothety that can contain unit balls. -/

namespace ComputationalGeometry

open Pointwise

variable {α : Type*}

/-- The attained maximum equal-ball radius for `n ≥ 2` centers in a compact
closed region with nonempty complement. -/
noncomputable def maxPackingRadius [NormedAddCommGroup α] [NormedSpace ℝ α]
    (K : Set α) {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K)
    (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty) : ℝ :=
  Classical.choose (exists_optimal_ballPacking K hn hK hne hcomp)

theorem maxPackingRadius_spec [NormedAddCommGroup α] [NormedSpace ℝ α]
    (K : Set α) {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K)
    (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty) :
    ∃ x : Fin n → α, IsBallPacking K (maxPackingRadius K hn hK hne hcomp) x ∧
      ∀ r (y : Fin n → α), IsBallPacking K r y →
        r ≤ maxPackingRadius K hn hK hne hcomp :=
  Classical.choose_spec (exists_optimal_ballPacking K hn hK hne hcomp)

/-- The maximum packing radius is antitone in the number of centers. -/
theorem maxPackingRadius_antitone [NormedAddCommGroup α] [NormedSpace ℝ α]
    (K : Set α) {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : n ≤ m)
    (hK : IsCompact K) (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty) :
    maxPackingRadius K hm hK hne hcomp ≤ maxPackingRadius K hn hK hne hcomp := by
  obtain ⟨x, hx, _⟩ := maxPackingRadius_spec K hm hK hne hcomp
  obtain ⟨y, hy, hmax⟩ := maxPackingRadius_spec K hn hK hne hcomp
  apply hmax _ _
  exact hx.comp_embedding (Fin.castLEEmb hnm)

/-- A positive dilation of `K` contains `n` unit balls exactly when its scale
times the maximum packing radius of `K` is at least one. -/
theorem exists_unitPacking_smul_iff [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K)
    (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty)
    {c : ℝ} (hc : 0 < c) :
    (∃ x : Fin n → α, IsBallPacking (c • K) 1 x) ↔
      1 ≤ c * maxPackingRadius K hn hK hne hcomp := by
  constructor
  · rintro ⟨x, hx⟩
    have hback0 := hx.smul (inv_pos.mpr hc)
    have hback : IsBallPacking (c⁻¹ • (c • K)) c⁻¹ (c⁻¹ • x) := by
      simpa using hback0
    have hset : c⁻¹ • (c • K) = K := by
      ext z
      simp only [Set.mem_smul_set]
      constructor
      · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
        simpa [smul_smul, hc.ne'] using hw
      · intro hz
        exact ⟨c • z, ⟨z, hz, rfl⟩, by simp [smul_smul, hc.ne']⟩
    rw [hset] at hback
    obtain ⟨_, _, hmax⟩ := maxPackingRadius_spec K hn hK hne hcomp
    have hle : c⁻¹ ≤ maxPackingRadius K hn hK hne hcomp := by
      simpa using hmax (c⁻¹) (c⁻¹ • x) hback
    have hm := mul_le_mul_of_nonneg_left hle hc.le
    have hcancel : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    nlinarith [hm]
  · intro hcR
    obtain ⟨x, hx, _⟩ := maxPackingRadius_spec K hn hK hne hcomp
    have hscaled := hx.smul hc
    have hradius : 0 ≤ (1 : ℝ) := by norm_num
    have hle : 1 ≤ c * maxPackingRadius K hn hK hne hcomp := hcR
    exact ⟨c • x, hscaled.mono_radius hradius hle⟩

/-- The least feasible positive homothety scale is attained at the reciprocal
of the maximum packing radius. -/
theorem exists_minimal_unitContainerScale [NormedAddCommGroup α] [NormedSpace ℝ α]
    {K : Set α} {n : ℕ} (hn : 2 ≤ n) (hK : IsCompact K)
    (hne : K.Nonempty) (hcomp : Kᶜ.Nonempty)
    (hR : 0 < maxPackingRadius K hn hK hne hcomp) :
    ∃ c : ℝ, 0 < c ∧ (∃ x : Fin n → α, IsBallPacking (c • K) 1 x) ∧
      ∀ d, 0 < d → (∃ x : Fin n → α, IsBallPacking (d • K) 1 x) → c ≤ d := by
  refine ⟨(maxPackingRadius K hn hK hne hcomp)⁻¹, inv_pos.mpr hR, ?_, ?_⟩
  · apply (exists_unitPacking_smul_iff hn hK hne hcomp (inv_pos.mpr hR)).2
    simpa [one_div] using (le_of_eq (inv_mul_cancel₀ (ne_of_gt hR)).symm)
  · intro d hd hfeas
    have hscale := (exists_unitPacking_smul_iff hn hK hne hcomp hd).1 hfeas
    calc
      (maxPackingRadius K hn hK hne hcomp)⁻¹ =
          (maxPackingRadius K hn hK hne hcomp)⁻¹ * 1 := by rw [mul_one]
      _ ≤ (maxPackingRadius K hn hK hne hcomp)⁻¹ *
          (d * maxPackingRadius K hn hK hne hcomp) :=
        mul_le_mul_of_nonneg_left hscale (inv_nonneg.mpr hR.le)
      _ = d := by field_simp [ne_of_gt hR]

end ComputationalGeometry
