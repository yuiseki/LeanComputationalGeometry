import LeanComputationalGeometry.Extremal.Packing.Compactness
import LeanComputationalGeometry.Extremal.Packing.ContainerScale
import LeanComputationalGeometry.Extremal.Packing.RegularPolygon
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

/-- The maximum equal-ball radius in the closed unit disk of the computational
plane. -/
private theorem unitDisk_compl_nonempty :
    (Metric.closedBall (0 : Point2D) 1)ᶜ.Nonempty := by
  let p : Point2D := Point2D.mk 2 0
  have hp : ‖p‖ = 2 := by
    have hsq : (2 : ℝ) ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [p, Point2D.mk]
    exact ((sq_eq_sq₀ (by norm_num) (norm_nonneg _)).1 hsq).symm
  refine ⟨p, ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
  rw [hp]
  norm_num

noncomputable def unitDiskMaxPackingRadius (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  maxPackingRadius (Metric.closedBall (0 : Point2D) 1) hn
    (isCompact_closedBall (0 : Point2D) 1)
    (by exact ⟨0, by simp [Metric.mem_closedBall]⟩)
    unitDisk_compl_nonempty

/-- The unit disk admits a positive-radius packing for every finite
`n ≥ 2`, witnessed by a regular polygon on the circle of radius `1/2`. -/
theorem unitDiskMaxPackingRadius_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < unitDiskMaxPackingRadius n hn := by
  let r := Real.sin (Real.pi / (n : ℝ)) / 2
  let x : Fin n → Point2D := fun i => regularPolygonPoint (1 / 2) i
  have hsin : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    have hnR : 0 < (n : ℝ) := by positivity
    have hpi : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hnR
    have hpi_lt : Real.pi / (n : ℝ) < Real.pi := by
      apply (div_lt_iff₀ hnR).2
      have hnR2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hpi hpi_lt
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 / 2 := by
    dsimp [r]
    have := Real.sin_le_one (Real.pi / (n : ℝ))
    linarith
  have hnorm (i : Fin n) : ‖x i‖ = (1 / 2 : ℝ) := by
    have hsq := norm_regularPolygonPoint (1 / 2) i
    have hnorm' := ((sq_eq_sq₀ (by norm_num) (norm_nonneg _)).1 hsq.symm).symm
    simpa [x] using hnorm'
  have hsep (i j : Fin n) (hij : i ≠ j) : 2 * r ≤ dist (x i) (x j) := by
    have h := dist_regularPolygonPoint_lower hn (by norm_num : 0 ≤ (1 / 2 : ℝ)) i j hij
    dsimp [x, r]
    nlinarith [h]
  have hpack : IsBallPacking (Metric.closedBall (0 : Point2D) 1) r x := by
    refine ⟨le_of_lt hr, ?_, ?_⟩
    · intro i z hz
      have hzi : dist z (x i) ≤ r := Metric.mem_closedBall.mp hz
      have hnormz : ‖z‖ ≤ 1 := by
        have hzdecomp : z = (z - x i) + x i := by abel
        rw [hzdecomp]
        calc
          ‖(z - x i) + x i‖ ≤ ‖z - x i‖ + ‖x i‖ := norm_add_le _ _
          _ = dist z (x i) + ‖x i‖ := by rw [dist_eq_norm]
          _ ≤ r + 1 / 2 := add_le_add hzi (le_of_eq (hnorm i))
          _ ≤ 1 := by linarith
      simpa [Metric.mem_closedBall, dist_zero_right] using hnormz
    · intro i j hij
      exact (disjoint_ball_ball_iff hr hr).2 (by simpa [two_mul] using hsep i j hij)
  obtain ⟨y, hy, hmax⟩ := maxPackingRadius_spec
    (Metric.closedBall (0 : Point2D) 1) hn
    (isCompact_closedBall (0 : Point2D) 1)
    (by exact ⟨0, by simp [Metric.mem_closedBall]⟩)
    unitDisk_compl_nonempty
  have hrlemax : r ≤ unitDiskMaxPackingRadius n hn := by
    exact hmax r x hpack
  dsimp [unitDiskMaxPackingRadius]
  exact lt_of_lt_of_le hr hrlemax

/-- The least dilation of the unit disk that contains `n` unit balls, for
`n ≥ 2`. -/
noncomputable def unitDiskContainerScale (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  (unitDiskMaxPackingRadius n hn)⁻¹

/-- A positive dilation of the unit disk contains `n` unit balls exactly when
its scale reaches the attained minimum. -/
theorem exists_unitDiskPacking_iff_scale {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : 0 < c) :
    (∃ x : Fin n → Point2D,
      IsBallPacking (c • Metric.closedBall (0 : Point2D) 1) 1 x) ↔
      unitDiskContainerScale n hn ≤ c := by
  let hK : IsCompact (Metric.closedBall (0 : Point2D) 1) :=
    isCompact_closedBall (0 : Point2D) 1
  let hne : (Metric.closedBall (0 : Point2D) 1).Nonempty :=
    ⟨0, by simp [Metric.mem_closedBall]⟩
  rw [exists_unitPacking_smul_iff hn hK hne unitDisk_compl_nonempty hc]
  have hM : 0 < unitDiskMaxPackingRadius n hn := unitDiskMaxPackingRadius_pos hn
  dsimp [unitDiskContainerScale]
  constructor
  · intro h
    change 1 ≤ c * unitDiskMaxPackingRadius n hn at h
    have hmul := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hM.le)
    have hcancel : c * unitDiskMaxPackingRadius n hn *
        (unitDiskMaxPackingRadius n hn)⁻¹ = c := by
      field_simp [hM.ne']
    simpa [hcancel] using hmul
  · intro h
    change 1 ≤ c * unitDiskMaxPackingRadius n hn
    have hmul := mul_le_mul_of_nonneg_right h hM.le
    have hcancel : (unitDiskMaxPackingRadius n hn)⁻¹ *
        unitDiskMaxPackingRadius n hn = 1 := inv_mul_cancel₀ hM.ne'
    simpa [hcancel] using hmul

/-- The minimum unit-disk container scale is monotone in the number of balls. -/
theorem unitDiskContainerScale_mono {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hnm : n ≤ m) :
    unitDiskContainerScale n hn ≤ unitDiskContainerScale m hm := by
  have hMmono := maxPackingRadius_antitone
    (K := Metric.closedBall (0 : Point2D) 1) hn hm hnm
    (isCompact_closedBall (0 : Point2D) 1)
    (by exact ⟨0, by simp [Metric.mem_closedBall]⟩)
    unitDisk_compl_nonempty
  change unitDiskMaxPackingRadius m hm ≤ unitDiskMaxPackingRadius n hn at hMmono
  have hMpos : 0 < unitDiskMaxPackingRadius m hm := unitDiskMaxPackingRadius_pos hm
  simpa [unitDiskContainerScale, one_div] using
    (one_div_le_one_div_of_le hMpos hMmono)

/-- One unit ball fits in a positive dilation of the unit disk exactly when
the dilation factor is at least one. -/
theorem exists_unitDiskPacking_one_iff_scale {c : ℝ} (hc : 0 < c) :
    (∃ x : Fin 1 → Point2D,
      IsBallPacking (c • Metric.closedBall (0 : Point2D) 1) 1 x) ↔
      1 ≤ c := by
  have hball : c • Metric.closedBall (0 : Point2D) 1 =
      Metric.closedBall (0 : Point2D) c :=
    smul_unitClosedBall_of_nonneg (E := Point2D) hc.le
  rw [hball]
  constructor
  · rintro ⟨x, hx⟩
    exact one_le_radius_of_isCircleInCirclePacking (by omega)
      ((isBallPacking_iff_isCircleInCirclePacking).mp hx)
  · intro hc1
    let x : Fin 1 → Point2D := fun _ => 0
    refine ⟨x, (isBallPacking_iff_isCircleInCirclePacking).mpr ?_⟩
    constructor
    · intro i
      simp [x]
      linarith
    · intro i j hij
      have hEq : i = j := Subsingleton.elim i j
      exact (hij hEq).elim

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

/-- The least scale of the unit disk that contains `n` unit balls equals the
circle-in-circle optimal radius. Equivalently, the maximum equal-ball radius
inside the unit disk is `Dₙ / (Dₙ + 2)`. -/
theorem unitDiskContainerScale_eq_circleInCircleOptimalRadius
    {n : ℕ} (hn : 2 ≤ n) :
    unitDiskContainerScale n hn = 1 + 2 / unitDiskMaxSeparation n hn := by
  apply le_antisymm
  · let c := 1 + 2 / unitDiskMaxSeparation n hn
    have hD : 0 < unitDiskMaxSeparation n hn := unitDiskMaxSeparation_pos hn
    have hc : 0 < c := by dsimp [c]; positivity
    have hcic : ∃ x : Fin n → Point2D, IsCircleInCirclePacking c x :=
      (exists_circleInCirclePacking_iff_unitDiskOptimalRadius hn).2 (le_of_eq rfl)
    have hball : c • Metric.closedBall (0 : Point2D) 1 =
        Metric.closedBall (0 : Point2D) c :=
      smul_unitClosedBall_of_nonneg (E := Point2D) hc.le
    have hpack : ∃ x : Fin n → Point2D,
        IsBallPacking (c • Metric.closedBall (0 : Point2D) 1) 1 x := by
      rcases hcic with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [hball]
      exact (isBallPacking_iff_isCircleInCirclePacking).mpr hx
    have hscale := (exists_unitDiskPacking_iff_scale hn hc).mp hpack
    simpa [c] using hscale
  · let c := unitDiskContainerScale n hn
    have hc : 0 < c := by
      dsimp [c, unitDiskContainerScale]
      exact inv_pos.mpr (unitDiskMaxPackingRadius_pos hn)
    have hpack : ∃ x : Fin n → Point2D,
        IsBallPacking (c • Metric.closedBall (0 : Point2D) 1) 1 x :=
      (exists_unitDiskPacking_iff_scale hn hc).2 (le_of_eq rfl)
    have hball : c • Metric.closedBall (0 : Point2D) 1 =
        Metric.closedBall (0 : Point2D) c :=
      smul_unitClosedBall_of_nonneg (E := Point2D) hc.le
    rcases hpack with ⟨x, hx⟩
    rw [hball] at hx
    have hcic : ∃ x : Fin n → Point2D, IsCircleInCirclePacking c x :=
      ⟨x, (isBallPacking_iff_isCircleInCirclePacking).mp hx⟩
    have hthreshold := (exists_circleInCirclePacking_iff_unitDiskOptimalRadius hn).mp hcic
    simpa [c] using hthreshold

/-- The maximum equal-ball radius in the unit disk is the maximin separation
divided by that separation plus two. -/
theorem unitDiskMaxPackingRadius_eq_maxSeparation_div_add_two
    {n : ℕ} (hn : 2 ≤ n) :
    unitDiskMaxPackingRadius n hn =
      unitDiskMaxSeparation n hn / (unitDiskMaxSeparation n hn + 2) := by
  have hD : 0 < unitDiskMaxSeparation n hn := unitDiskMaxSeparation_pos hn
  have hscale := unitDiskContainerScale_eq_circleInCircleOptimalRadius hn
  dsimp [unitDiskContainerScale] at hscale
  calc
    unitDiskMaxPackingRadius n hn =
        ((unitDiskMaxPackingRadius n hn)⁻¹)⁻¹ := by simp
    _ = (1 + 2 / unitDiskMaxSeparation n hn)⁻¹ := by rw [hscale]
    _ = unitDiskMaxSeparation n hn / (unitDiskMaxSeparation n hn + 2) := by
      field_simp [ne_of_gt hD]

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

/-- The area lower bound immediately yields a rational integer lower bound by
rounding `sqrt n` down to `Nat.sqrt n`. -/
theorem circleInCircle_natSqrt_lower_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    (Nat.sqrt n : ℝ) ≤ R := by
  have hnat : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  exact hnat.trans (sqrt_card_le_of_circleInCirclePacking hn h)

/-- Any integer whose square is at most the packing cardinality is a rational
lower bound for the container radius. This form is convenient for producing
small exact bounds without introducing square roots into downstream statements.
-/
theorem circleInCircle_integer_lower_bound_of_sq_le {m n : ℕ} (hn : 1 ≤ n)
    (hm : m ^ 2 ≤ n) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) : (m : ℝ) ≤ R := by
  have hroot : m ≤ Nat.sqrt n := (Nat.le_sqrt').2 hm
  have hroot_real : (m : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hroot
  exact hroot_real.trans (circleInCircle_natSqrt_lower_bound hn h)

/-- A rational `p/q` is a packing-radius lower bound whenever the exact
integer inequality `p^2 ≤ n q^2` holds. This avoids floating-point estimates
when extracting decimal-precision consequences of the area bound.
-/
theorem circleInCircle_rational_lower_bound_of_sq_le {p q n : ℕ} (hn : 1 ≤ n)
    (hq : 0 < q) (hm : p ^ 2 ≤ n * q ^ 2) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) : (p : ℝ) / q ≤ R := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpq_nonneg : 0 ≤ (p : ℝ) / q := by positivity
  have hpq_sq : ((p : ℝ) / q) ^ 2 ≤ (n : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hqR)).2
    exact_mod_cast hm
  have hpq_sqrt : (p : ℝ) / q ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hpq_sq
  exact hpq_sqrt.trans (sqrt_card_le_of_circleInCirclePacking hn h)

/-- The area theorem yields a rigorously certified lower bound rounded down to
the nearest thousandth. The numerator is computed by `Nat.sqrt` using integer
arithmetic only.
-/
theorem circleInCircle_milli_lower_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {x : Fin n → Point2D} (h : IsCircleInCirclePacking R x) :
    (Nat.sqrt (n * 1000000) : ℝ) / 1000 ≤ R := by
  apply circleInCircle_rational_lower_bound_of_sq_le hn (by norm_num) ?_ h
  simpa [show (1000 : ℕ) ^ 2 = 1000000 by norm_num] using
    Nat.sqrt_le' (n * 1000000)

/-- Explicit integer consequences of the area bound throughout `n = 22..36`:
the radius is at least four, at least five from `n = 25`, and at least six at
`n = 36`. These are exact rational bounds, not rounded decimal comparisons.
-/
theorem circleInCircle_lower_bounds_22_to_36 {n : ℕ} (hn22 : 22 ≤ n)
    (hn36 : n ≤ 36) {R : ℝ} {x : Fin n → Point2D}
    (h : IsCircleInCirclePacking R x) :
    (4 : ℝ) ≤ R ∧ (25 ≤ n → (5 : ℝ) ≤ R) ∧ (n = 36 → (6 : ℝ) ≤ R) := by
  have hn : 1 ≤ n := by omega
  refine ⟨?_, ?_, ?_⟩
  · exact circleInCircle_integer_lower_bound_of_sq_le hn (by norm_num; omega) h
  · intro hn25
    exact circleInCircle_integer_lower_bound_of_sq_le hn (by norm_num; omega) h
  · intro hn_eq
    exact circleInCircle_integer_lower_bound_of_sq_le hn (by norm_num; omega) h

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
