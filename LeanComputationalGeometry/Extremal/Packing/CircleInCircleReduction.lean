import LeanComputationalGeometry.Extremal.Packing.Compactness
import LeanComputationalGeometry.Extremal.Packing.DiskGeometry
import LeanComputationalGeometry.Extremal.Packing.AreaBound
import LeanComputationalGeometry.Extremal.Packing.MomentBound
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-! # Circle-in-circle packing as a unit-disk maximin problem -/

namespace ComputationalGeometry

open Pointwise
open scoped ENNReal

/-- The maximum minimum separation of `n` points in the unit disk of the
computational plane. -/
noncomputable def unitDiskMaxSeparation (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  maxSeparation (K := Metric.closedBall (0 : Point2D) 1) (n := n) hn
    (isCompact_closedBall (0 : Point2D) 1)
    (by exact ⟨0, by simp [Metric.mem_closedBall]⟩)

/-- The unit disk contains any finite number of distinct points. -/
theorem exists_injective_points_unitDisk {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin n → Point2D, Function.Injective x ∧
      ∀ i, x i ∈ Metric.closedBall (0 : Point2D) 1 := by
  let x : Fin n → Point2D := fun i =>
    Point2D.mk (((i.val : ℝ) + 1) / ((n : ℝ) + 1)) 0
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    have hcoord := congrArg Point2D.x hij
    have hquot : ((i.val : ℝ) + 1) / ((n : ℝ) + 1) =
        ((j.val : ℝ) + 1) / ((n : ℝ) + 1) := by
      simpa [x] using hcoord
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    have hval : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := by
      field_simp [hden] at hquot
      linarith
    apply Fin.ext
    exact_mod_cast (add_right_cancel hval)
  · intro i
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    let a : ℝ := ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by
      dsimp [a]
      rw [div_le_one (by positivity : 0 < (n : ℝ) + 1)]
      linarith
    have hnorm : ‖Point2D.mk a 0‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Point2D.mk]
    have hnormle : ‖Point2D.mk a 0‖ ≤ 1 := by
      nlinarith [norm_nonneg (Point2D.mk a 0)]
    simpa [x, a, Metric.mem_closedBall, dist_zero_right] using hnormle

/-- The optimal separation in the unit disk is positive for every `n ≥ 2`. -/
theorem unitDiskMaxSeparation_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < unitDiskMaxSeparation n hn := by
  apply maxSeparation_pos_of_exists_injective hn (isCompact_closedBall (0 : Point2D) 1)
    (by exact ⟨0, by simp [Metric.mem_closedBall]⟩)
  obtain ⟨x, hxinj, hxK⟩ := exists_injective_points_unitDisk (n := n) (by omega)
  exact ⟨x, hxinj, hxK⟩

/-- A nonempty packing of at least two unit circles needs a container radius
strictly greater than one. -/
theorem one_lt_radius_of_circleInCirclePacking {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) : 1 < R := by
  by_contra hR
  have hRle : R ≤ 1 := le_of_not_gt hR
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by norm_num [i, j]
  have hxi : ‖x i‖ ≤ R - 1 := h.1 i
  have hxj : ‖x j‖ ≤ R - 1 := h.1 j
  have hxi0 : x i = 0 := norm_eq_zero.mp (by have := norm_nonneg (x i); linarith)
  have hxj0 : x j = 0 := norm_eq_zero.mp (by have := norm_nonneg (x j); linarith)
  have hdist := h.2 i j hij
  rw [hxi0, hxj0, dist_self] at hdist
  norm_num at hdist

set_option maxHeartbeats 400000

/-- For a container of radius greater than one, packing unit circles is
equivalent to separating their centers in the dilated unit disk. The
feasibility threshold is the unit-disk maximin separation scaled by `R - 1`.
The separate `R ≤ 1` case is impossible for `n ≥ 2`. -/
theorem exists_circleInCirclePacking_iff_unitDiskMaxSeparation
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 < R) :
    (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      2 ≤ (R - 1) * unitDiskMaxSeparation n hn := by
  let hK : IsCompact (Metric.closedBall (0 : Point2D) 1) :=
    isCompact_closedBall (0 : Point2D) 1
  let hne : (Metric.closedBall (0 : Point2D) 1).Nonempty :=
    ⟨0, by simp [Metric.mem_closedBall]⟩
  have hc : 0 < R - 1 := by linarith
  have hball : (R - 1) • Metric.closedBall (0 : Point2D) 1 =
      Metric.closedBall 0 (R - 1) :=
    smul_unitClosedBall_of_nonneg (E := Point2D) (by linarith)
  rw [show (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      ∃ x : Fin n → Point2D, IsSep (Metric.closedBall (0 : Point2D) (R - 1)) 2 x by
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨x, (by
            constructor
            · intro i
              rw [Metric.mem_closedBall, dist_zero_right]
              exact hx.1 i
            · exact hx.2)⟩
        · rintro ⟨x, hx⟩
          refine ⟨x, ?_⟩
          constructor
          · intro i
            have hi := hx.1 i
            simpa [Metric.mem_closedBall, dist_zero_right] using hi
          · exact hx.2]
  rw [← hball]
  simpa [unitDiskMaxSeparation] using
    (exists_isSep_smul_iff (K := Metric.closedBall (0 : Point2D) 1) hn hK hne hc
      (δ := 2))

/-- Exact container radius: the circle-in-circle problem for `n ≥ 2` is the
unit-disk maximin problem, with optimal radius `1 + 2 / Dₙ`. -/
theorem exists_circleInCirclePacking_iff_unitDiskOptimalRadius
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ} :
    (∃ x : Fin n → Point2D, IsCircleInCirclePacking R x) ↔
      1 + 2 / unitDiskMaxSeparation n hn ≤ R := by
  have hD : 0 < unitDiskMaxSeparation n hn := unitDiskMaxSeparation_pos hn
  constructor
  · rintro ⟨x, hx⟩
    have hR : 1 < R := one_lt_radius_of_circleInCirclePacking hn hx
    have hsep := (exists_circleInCirclePacking_iff_unitDiskMaxSeparation hn hR).mp ⟨x, hx⟩
    have hmul : 2 / unitDiskMaxSeparation n hn ≤ R - 1 := by
      apply (div_le_iff₀ hD).2
      nlinarith [hsep]
    linarith
  · intro hR
    have hRgt : 1 < R := by
      have : 0 < 2 / unitDiskMaxSeparation n hn := by positivity
      linarith
    apply (exists_circleInCirclePacking_iff_unitDiskMaxSeparation hn hRgt).mpr
    apply (div_le_iff₀ hD).1
    nlinarith

/-- Area bound for unit circles packed in a radius-`R` disk: the total area
of their open interiors is at most the container's area. -/
theorem circleInCircle_area_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    (n : ℝ≥0∞) * ENNReal.ofReal Real.pi ≤
      ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi := by
  have hR : 1 ≤ R := one_le_radius_of_isCircleInCirclePacking hn h
  have hsub : ∀ i, Metric.ball (x i) 1 ⊆ Metric.closedBall (0 : Point2D) R := by
    intro i
    have hclosed :=
      (closedBall_subset_originClosedBall_iff_of_nontrivial (E := Point2D)
        (x := x i) (r := 1) (R := R) (by norm_num)).2 (by linarith [h.1 i])
    exact Metric.ball_subset_closedBall.trans hclosed
  have hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint
      (fun i => Metric.ball (x i) 1) := by
    intro i _ j _ hij
    apply (disjoint_ball_ball_iff (by norm_num) (by norm_num)).2
    linarith [h.2 i j hij]
  have harea := sum_volume_planarBall_le hsub hdisj
  simpa [Fintype.card_fin, volume_planarClosedBall] using harea

/-- The classical area lower bound for circle-in-circle packing. -/
theorem sqrt_card_le_of_circleInCirclePacking {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    Real.sqrt n ≤ R := by
  have hR : 0 ≤ R := le_trans (by norm_num) (one_le_radius_of_isCircleInCirclePacking hn h)
  have harea := circleInCircle_area_bound hn h
  have hreal : (n : ℝ) * Real.pi ≤ R ^ 2 * Real.pi := by
    have hlt := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr harea
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal, hR,
      Real.pi_nonneg] using hlt
  rw [mul_comm (n : ℝ) Real.pi, mul_comm (R ^ 2) Real.pi] at hreal
  have hsq : (n : ℝ) ≤ R ^ 2 := (mul_le_mul_iff_right₀ Real.pi_pos).mp hreal
  exact Real.sqrt_le_iff.mpr ⟨hR, hsq⟩

/-- Second-moment lower bound for packing `n` unit circles in a disk. -/
theorem moment_lower_bound_of_circleInCirclePacking {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    1 + Real.sqrt (2 * ((n : ℝ) - 1) / n) ≤ R := by
  have hR : 1 ≤ R := one_le_radius_of_isCircleInCirclePacking (by omega) h
  have hρ : 0 ≤ R - 1 := by linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmoment := moment_separation_bound x (δ := 2) (ρ := R - 1)
    (by norm_num) hρ (by
      intro i j hij
      have hd := h.2 i j hij
      simpa [dist_eq_norm, norm_sub_rev] using hd) (fun i => h.1 i)
  have hrad : 2 * ((n : ℝ) - 1) / n ≤ (R - 1) ^ 2 := by
    apply (div_le_iff₀ hnpos).2
    nlinarith [hmoment]
  have hsqrt := (Real.sqrt_le_iff).2 ⟨hρ, hrad⟩
  linarith

end ComputationalGeometry
