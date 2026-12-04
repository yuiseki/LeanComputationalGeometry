import LeanComputationalGeometry.Extremal.ConvexPolygon
import LeanComputationalGeometry.Extremal.OrderType
import LeanComputationalGeometry.Distance
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Support function and width of a convex polygon

For vertices `V : Fin n → Point2D` and a direction `(α, β)`:

- `supportFn V α β = max_i (α x_i + β y_i)`, the support function of the
  vertex set (equal to that of its convex hull, since a linear functional is
  maximized at a vertex);
- `widthFn V α β = supportFn V α β + supportFn V (−α) (−β)`, the width of the
  polygon across the direction (`max − min` of the functional).

`sum_abs_lf_eq_two_width`: for a strictly convex polygon the total variation
of any linear functional around the boundary is twice the width
(`sum_abs_lf_eq`). With the direction and its normal this gives the
perimeter of the circumscribed rectangle in any orientation
(`rect_perimeter_eq`); `(1, 0)` and `(0, 1)` give `l1_perimeter_eq`.
The support function is additive under translation, positively homogeneous,
and covariant under linear maps (`supportFn_matMap`; rotations are the case
of an orthogonal matrix), so the width is invariant under translation and
rotation and scales with similarity.

Not done here: Cauchy's formula (perimeter as the integral of the width over
directions) and rotating calipers; both would build on `widthFn`.
-/

namespace ComputationalGeometry

open Point2D Finset

variable {n : ℕ} [NeZero n]

private noncomputable def quarterTurnAbsSum (θ : ℝ) : ℝ := |Real.cos θ| + |Real.sin θ|

/-- The absolute sine-cosine sum has period `π/2` and integral `2` over a
quarter turn, independent of the starting phase. -/
private theorem integral_quarterTurnAbsSum_shift (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), quarterTurnAbsSum (θ + φ)) = 2 := by
  let f := quarterTurnAbsSum
  have hperiod : Function.Periodic f (Real.pi / 2) := by
    intro θ
    simp [f, quarterTurnAbsSum, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, abs_neg, add_comm]
  have hbase : (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) = 2 := by
    have hnonneg : 0 ≤ Real.pi / 2 := by positivity
    have hfun : Set.EqOn f (fun θ => Real.cos θ + Real.sin θ)
        (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      have hθ' : θ ∈ Set.Icc 0 (Real.pi / 2) := by
        rw [Set.uIcc_of_le hnonneg] at hθ
        exact hθ
      have hcos : 0 ≤ Real.cos θ := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · nlinarith [hθ'.1, hθ'.2, Real.pi_pos]
        · nlinarith [hθ'.1, hθ'.2, Real.pi_pos]
      have hsin : 0 ≤ Real.sin θ := by
        apply Real.sin_nonneg_of_mem_Icc
        constructor
        · nlinarith [hθ'.1, hθ'.2, Real.pi_pos]
        · nlinarith [hθ'.1, hθ'.2, Real.pi_pos]
      simp [f, quarterTurnAbsSum, abs_of_nonneg hcos, abs_of_nonneg hsin]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_add
      (Real.continuous_cos.intervalIntegrable 0 (Real.pi / 2))
      (Real.continuous_sin.intervalIntegrable 0 (Real.pi / 2)), integral_cos, integral_sin]
    norm_num
  calc
    (∫ θ in (0 : ℝ)..(Real.pi / 2), f (θ + φ)) =
        ∫ θ in (0 : ℝ) + φ..(Real.pi / 2) + φ, f θ := by
          rw [intervalIntegral.integral_comp_add_right]
    _ = ∫ θ in φ..φ + Real.pi / 2, f θ := by
      congr 1
      · ring
      · ring
    _ = ∫ θ in (0 : ℝ)..(0 + Real.pi / 2), f θ := hperiod.intervalIntegral_add_eq φ 0
    _ = 2 := by simpa using hbase

/-- Averaging the L1 length of a vector over all rotations through a quarter
turn gives twice its Euclidean length. This converts the rotated rectangle
perimeter estimate into the exact circular perimeter constant. -/
theorem integral_rotated_l1_vector (v : Point2D) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      |lf (Real.cos θ) (-Real.sin θ) v| +
        |lf (Real.sin θ) (Real.cos θ) v|) = 2 * ‖v‖ := by
  by_cases hv : v = 0
  · subst v
    simp [lf]
  let z : ℂ := (v.x : ℂ) + v.y * Complex.I
  have hz : z ≠ 0 := by
    intro hz0
    apply hv
    apply Point2D.ext
    · have h := congrArg Complex.re hz0
      simpa [z] using h
    · have h := congrArg Complex.im hz0
      simpa [z] using h
  have hnormSq : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
      mul_one]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Point2D.x, Point2D.y]
    ring
  have hnorm : ‖z‖ = ‖v‖ := by
    have hzpos : 0 ≤ ‖z‖ := norm_nonneg _
    have hvpos : 0 ≤ ‖v‖ := norm_nonneg _
    nlinarith
  have hx : v.x = ‖v‖ * Real.cos z.arg := by
    calc
      v.x = z.re := by simp [z]
      _ = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
      _ = ‖v‖ * Real.cos z.arg := by rw [hnorm]
  have hy : v.y = ‖v‖ * Real.sin z.arg := by
    calc
      v.y = z.im := by simp [z]
      _ = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
      _ = ‖v‖ * Real.sin z.arg := by rw [hnorm]
  have hfirst (θ : ℝ) :
      lf (Real.cos θ) (-Real.sin θ) v =
        ‖v‖ * Real.cos (θ + z.arg) := by
    rw [lf, hx, hy, Real.cos_add]
    ring
  have hsecond (θ : ℝ) :
      lf (Real.sin θ) (Real.cos θ) v =
        ‖v‖ * Real.sin (θ + z.arg) := by
    rw [lf, hx, hy, Real.sin_add]
    ring
  have hnormNonneg : 0 ≤ ‖v‖ := norm_nonneg _
  calc
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      |lf (Real.cos θ) (-Real.sin θ) v| +
        |lf (Real.sin θ) (Real.cos θ) v|) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ‖v‖ * quarterTurnAbsSum (θ + z.arg) := by
          apply intervalIntegral.integral_congr
          intro θ hθ
          change |lf (Real.cos θ) (-Real.sin θ) v| +
            |lf (Real.sin θ) (Real.cos θ) v| =
            ‖v‖ * quarterTurnAbsSum (θ + z.arg)
          rw [hfirst θ, hsecond θ]
          simp [quarterTurnAbsSum, abs_of_nonneg hnormNonneg]
          ring
    _ = ‖v‖ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        quarterTurnAbsSum (θ + z.arg) := intervalIntegral.integral_const_mul ‖v‖ _
    _ = 2 * ‖v‖ := by rw [integral_quarterTurnAbsSum_shift]; ring

/-- The linear functional `lf` is the inner product with its coefficient
vector. -/
theorem lf_eq_inner (α β : ℝ) (p : Point2D) :
    lf α β p = inner ℝ (Point2D.mk α β) p := by
  rw [inner_eq_dot]
  simp [lf, dot]

/-- A unit coefficient vector makes `lf` bounded by the Euclidean norm. -/
theorem abs_lf_le_norm_of_norm_eq_one {α β : ℝ} (p : Point2D)
    (hdir : ‖Point2D.mk α β‖ = 1) : |lf α β p| ≤ ‖p‖ := by
  rw [lf_eq_inner]
  calc
    |inner ℝ (Point2D.mk α β) p| ≤ ‖Point2D.mk α β‖ * ‖p‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖p‖ := by rw [hdir]; ring

/-- The two orthogonal trigonometric coefficient vectors used by rotation
have unit Euclidean norm. -/
theorem rotated_coefficient_norms (θ : ℝ) :
    ‖Point2D.mk (Real.cos θ) (-Real.sin θ)‖ = 1 ∧
      ‖Point2D.mk (Real.sin θ) (Real.cos θ)‖ = 1 := by
  have hfirst : ‖Point2D.mk (Real.cos θ) (-Real.sin θ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Point2D.mk]
  have hsecond : ‖Point2D.mk (Real.sin θ) (Real.cos θ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Point2D.mk]
  constructor
  · have hn := norm_nonneg (Point2D.mk (Real.cos θ) (-Real.sin θ))
    nlinarith
  · have hn := norm_nonneg (Point2D.mk (Real.sin θ) (Real.cos θ))
    nlinarith

/-- Rotational averaging commutes with a finite sum of planar edge vectors.
This is the integration form needed to compare total polygonal perimeter
with the perimeters of rotated bounding rectangles. -/
theorem integral_rotated_l1_sum {n : ℕ} (v : Fin n → Point2D) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      ∑ i, (|lf (Real.cos θ) (-Real.sin θ) (v i)| +
        |lf (Real.sin θ) (Real.cos θ) (v i)|)) =
      2 * ∑ i, ‖v i‖ := by
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_rotated_l1_vector]
    rw [Finset.mul_sum]
  · intro i hi
    have hcont : Continuous (fun θ : ℝ =>
        |lf (Real.cos θ) (-Real.sin θ) (v i)| +
        |lf (Real.sin θ) (Real.cos θ) (v i)|) := by
      dsimp [lf]
      fun_prop
    exact hcont.intervalIntegrable 0 (Real.pi / 2)

/-- The support function of the vertex set in the direction `(α, β)`. -/
noncomputable def supportFn (V : Fin n → Point2D) (α β : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => lf α β (V i)

/-- The width across the direction `(α, β)`. -/
noncomputable def widthFn (V : Fin n → Point2D) (α β : ℝ) : ℝ :=
  supportFn V α β + supportFn V (-α) (-β)

theorem lf_le_supportFn (V : Fin n → Point2D) (α β : ℝ) (i : Fin n) :
    lf α β (V i) ≤ supportFn V α β :=
  le_sup' (fun i => lf α β (V i)) (mem_univ i)

theorem supportFn_le_iff {V : Fin n → Point2D} {α β c : ℝ} :
    supportFn V α β ≤ c ↔ ∀ i, lf α β (V i) ≤ c := by
  simp [supportFn, sup'_le_iff]

/-- Moving every indexed point by at most `ε` changes a support value in a
unit direction by at most `ε`. -/
theorem supportFn_abs_sub_le_of_pointwise_close
    {V W : Fin n → Point2D} {ε α β : ℝ}
    (hdir : ‖Point2D.mk α β‖ = 1)
    (hclose : ∀ i, ‖V i - W i‖ ≤ ε) :
    |supportFn V α β - supportFn W α β| ≤ ε := by
  have hforward : supportFn V α β ≤ supportFn W α β + ε := by
    apply supportFn_le_iff.mpr
    intro i
    have hlin : lf α β (V i - W i) = lf α β (V i) - lf α β (W i) := by
      simp only [lf, x_sub, y_sub]
      ring
    have hpoint : |lf α β (V i) - lf α β (W i)| ≤ ε := by
      rw [← hlin]
      exact (abs_lf_le_norm_of_norm_eq_one (V i - W i) hdir).trans (hclose i)
    have hle := (abs_le.mp hpoint).2
    linarith [lf_le_supportFn W α β i]
  have hbackward : supportFn W α β ≤ supportFn V α β + ε := by
    apply supportFn_le_iff.mpr
    intro i
    have hlin : lf α β (W i - V i) = lf α β (W i) - lf α β (V i) := by
      simp only [lf, x_sub, y_sub]
      ring
    have hnorm : ‖W i - V i‖ ≤ ε := by
      rw [norm_sub_rev]
      exact hclose i
    have hpoint : |lf α β (W i) - lf α β (V i)| ≤ ε := by
      rw [← hlin]
      exact (abs_lf_le_norm_of_norm_eq_one (W i - V i) hdir).trans hnorm
    have hle := (abs_le.mp hpoint).2
    linarith [lf_le_supportFn V α β i]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The support function depends only on the convex hull of the finite point
configuration. -/
theorem supportFn_eq_of_convexHull_eq
    {m : ℕ} [NeZero m] {V : Fin n → Point2D} {W : Fin m → Point2D}
    (hHull : convexHull ℝ (Set.range V) = convexHull ℝ (Set.range W))
    (α β : ℝ) :
    supportFn V α β = supportFn W α β := by
  have hlin : IsLinearMap ℝ (fun p : Point2D => lf α β p) := by
    refine ⟨?_, ?_⟩
    · intro p q
      simp only [lf, x_add, y_add]
      ring
    · intro c p
      simp only [smul_eq_mul, lf, x_smul, y_smul]
      ring
  have hWrange : Set.range W ⊆ {p | lf α β p ≤ supportFn W α β} := by
    rintro p ⟨i, rfl⟩
    exact lf_le_supportFn W α β i
  have hWconvexHull : convexHull ℝ (Set.range W) ⊆
      {p | lf α β p ≤ supportFn W α β} :=
    convexHull_min hWrange (convex_halfSpace_le hlin _)
  have hVsub : ∀ i, V i ∈ convexHull ℝ (Set.range W) := by
    intro i
    rw [← hHull]
    exact subset_convexHull ℝ (Set.range V) ⟨i, rfl⟩
  have hVle : supportFn V α β ≤ supportFn W α β := by
    apply supportFn_le_iff.mpr
    intro i
    exact hWconvexHull (hVsub i)
  have hVrange : Set.range V ⊆ {p | lf α β p ≤ supportFn V α β} := by
    rintro p ⟨i, rfl⟩
    exact lf_le_supportFn V α β i
  have hVconvexHull : convexHull ℝ (Set.range V) ⊆
      {p | lf α β p ≤ supportFn V α β} :=
    convexHull_min hVrange (convex_halfSpace_le hlin _)
  have hWsub : ∀ i, W i ∈ convexHull ℝ (Set.range V) := by
    intro i
    rw [hHull]
    exact subset_convexHull ℝ (Set.range W) ⟨i, rfl⟩
  have hWle : supportFn W α β ≤ supportFn V α β := by
    apply supportFn_le_iff.mpr
    intro i
    exact hVconvexHull (hWsub i)
  exact le_antisymm hVle hWle

/-- A point set contained in the radius-`ρ` disk has width at most `2ρ` in
each of the two directions used by rotation. -/
theorem rotated_widthFn_le_two_mul_radius {V : Fin n → Point2D} {ρ : ℝ}
    (hV : ∀ i, ‖V i‖ ≤ ρ) (θ : ℝ) :
    widthFn V (Real.cos θ) (-Real.sin θ) ≤ 2 * ρ ∧
      widthFn V (Real.sin θ) (Real.cos θ) ≤ 2 * ρ := by
  have hn1 := (rotated_coefficient_norms θ).1
  have hn2 := (rotated_coefficient_norms θ).2
  have hn1neg : ‖Point2D.mk (-(Real.cos θ)) (Real.sin θ)‖ = 1 := by
    have heq : Point2D.mk (-(Real.cos θ)) (Real.sin θ) =
        -Point2D.mk (Real.cos θ) (-Real.sin θ) := by
      apply Point2D.ext <;> simp
    rw [heq, norm_neg, hn1]
  have hn2neg : ‖Point2D.mk (-(Real.sin θ)) (-(Real.cos θ))‖ = 1 := by
    have heq : Point2D.mk (-(Real.sin θ)) (-(Real.cos θ)) =
        -Point2D.mk (Real.sin θ) (Real.cos θ) := by
      apply Point2D.ext <;> simp
    rw [heq, norm_neg, hn2]
  have h1 : supportFn V (Real.cos θ) (-Real.sin θ) ≤ ρ :=
    supportFn_le_iff.mpr fun i => le_trans (le_trans (le_abs_self _)
      (abs_lf_le_norm_of_norm_eq_one (V i) hn1)) (hV i)
  have h1neg : supportFn V (-(Real.cos θ)) (Real.sin θ) ≤ ρ :=
    supportFn_le_iff.mpr fun i => le_trans (le_trans (le_abs_self _)
      (abs_lf_le_norm_of_norm_eq_one (V i) hn1neg)) (hV i)
  have h2 : supportFn V (Real.sin θ) (Real.cos θ) ≤ ρ :=
    supportFn_le_iff.mpr fun i => le_trans (le_trans (le_abs_self _)
      (abs_lf_le_norm_of_norm_eq_one (V i) hn2)) (hV i)
  have h2neg : supportFn V (-(Real.sin θ)) (-(Real.cos θ)) ≤ ρ :=
    supportFn_le_iff.mpr fun i => le_trans (le_trans (le_abs_self _)
      (abs_lf_le_norm_of_norm_eq_one (V i) hn2neg)) (hV i)
  constructor
  · unfold widthFn
    simp only [neg_neg]
    linarith
  · unfold widthFn
    linarith


theorem lf_neg (α β : ℝ) (p : Point2D) : lf (-α) (-β) p = -lf α β p := by
  simp only [lf]; ring

theorem supportFn_eq_of_max {V : Fin n → Point2D} {α β : ℝ} {M : Fin n}
    (hM : ∀ i, lf α β (V i) ≤ lf α β (V M)) : supportFn V α β = lf α β (V M) :=
  le_antisymm (supportFn_le_iff.mpr hM) (lf_le_supportFn V α β M)

theorem widthFn_eq {V : Fin n → Point2D} {α β : ℝ} {s M : Fin n}
    (h : ∀ i, lf α β (V s) ≤ lf α β (V i) ∧ lf α β (V i) ≤ lf α β (V M)) :
    widthFn V α β = lf α β (V M) - lf α β (V s) := by
  unfold widthFn
  rw [supportFn_eq_of_max fun i => (h i).2,
    supportFn_eq_of_max (M := s) fun i => by rw [lf_neg, lf_neg]; linarith [(h i).1], lf_neg]
  ring

theorem widthFn_nonneg (V : Fin n → Point2D) (α β : ℝ) : 0 ≤ widthFn V α β := by
  have h1 := lf_le_supportFn V α β 0
  have h2 := lf_le_supportFn V (-α) (-β) 0
  rw [lf_neg] at h2
  unfold widthFn; linarith

/-- **Total variation is twice the width.** -/
theorem sum_abs_lf_eq_two_width {V : Fin n → Point2D} (hn : 3 ≤ n) (hV : StrictlyConvexSeq V)
    (α β : ℝ) : ∑ i, |lf α β (V (i + 1)) - lf α β (V i)| = 2 * widthFn V α β := by
  obtain ⟨s, M, h, hsum⟩ := sum_abs_lf_eq hn hV α β
  rw [hsum, widthFn_eq h]

/-- **The circumscribed rectangle in any orientation.** For a direction
`(α, β)` and its normal `(−β, α)`, the sum of the two total variations around
a convex polygon is twice the rectangle's half-perimeter: the perimeter of
the bounding rectangle with sides along these directions (for a unit
direction). -/
theorem rect_perimeter_eq {V : Fin n → Point2D} (hn : 3 ≤ n) (hV : StrictlyConvexSeq V)
    (α β : ℝ) :
    ∑ i, (|lf α β (V (i + 1)) - lf α β (V i)| + |lf (-β) α (V (i + 1)) - lf (-β) α (V i)|) =
      2 * (widthFn V α β + widthFn V (-β) α) := by
  rw [sum_add_distrib, sum_abs_lf_eq_two_width hn hV, sum_abs_lf_eq_two_width hn hV]; ring

/-- Cauchy's perimeter formula for a strictly convex polygon: its perimeter
is the integral of its width over all unoriented directions. -/
theorem strictlyConvexSeq_perimeter_eq_integral_width
    {V : Fin n → Point2D} (hn : 3 ≤ n) (hV : StrictlyConvexSeq V) :
    (∑ i, ‖V (i + 1) - V i‖) =
      ∫ θ in (0 : ℝ)..Real.pi, widthFn V (Real.cos θ) (Real.sin θ) := by
  let edges : Fin n → Point2D := fun i => V (i + 1) - V i
  let f : ℝ → ℝ := fun θ => ∑ i,
    (|lf (Real.cos θ) (-Real.sin θ) (edges i)| +
      |lf (Real.sin θ) (Real.cos θ) (edges i)|)
  let w : ℝ → ℝ := fun θ => widthFn V (Real.cos θ) (Real.sin θ)
  have hwcont : Continuous w := by
    dsimp [w, widthFn]
    have hplus : Continuous (fun θ => supportFn V (Real.cos θ) (Real.sin θ)) := by
      unfold supportFn
      apply Continuous.finset_sup'_apply univ_nonempty
      intro i hi
      dsimp [lf]
      fun_prop
    have hminus : Continuous (fun θ => supportFn V (-Real.cos θ) (-Real.sin θ)) := by
      unfold supportFn
      apply Continuous.finset_sup'_apply univ_nonempty
      intro i hi
      dsimp [lf]
      fun_prop
    exact hplus.add hminus
  have hrect (θ : ℝ) : f θ = 2 * (w (Real.pi - θ) + w (Real.pi / 2 - θ)) := by
    have h := rect_perimeter_eq hn hV (Real.cos θ) (-Real.sin θ)
    have hfirst : w (Real.pi - θ) = widthFn V (Real.cos θ) (-Real.sin θ) := by
      dsimp [w]
      have hsymm (a b : ℝ) : widthFn V (-a) (-b) = widthFn V a b := by
        unfold widthFn
        simp only [neg_neg]
        ring
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      simpa only [neg_neg] using hsymm (Real.cos θ) (-Real.sin θ)
    have hsecond : w (Real.pi / 2 - θ) = widthFn V (Real.sin θ) (Real.cos θ) := by
      dsimp [w]
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hsum : f θ = ∑ i,
        (|lf (Real.cos θ) (-Real.sin θ) (V (i + 1)) -
            lf (Real.cos θ) (-Real.sin θ) (V i)| +
          |lf (Real.sin θ) (Real.cos θ) (V (i + 1)) -
            lf (Real.sin θ) (Real.cos θ) (V i)|) := by
      dsimp [f, edges]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [lf, x_sub, y_sub]
      ring_nf
    simp only [neg_neg] at h
    calc
      f θ = 2 * (widthFn V (Real.cos θ) (-Real.sin θ) +
          widthFn V (Real.sin θ) (Real.cos θ)) := by rw [hsum, h]
      _ = 2 * (w (Real.pi - θ) + w (Real.pi / 2 - θ)) := by rw [← hfirst, ← hsecond]
  have hmean := integral_rotated_l1_sum edges
  have hfrepr : (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) =
      2 * ((∫ θ in (0 : ℝ)..(Real.pi / 2), w (Real.pi - θ)) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), w (Real.pi / 2 - θ)) := by
    have hw1 : Continuous (fun θ => w (Real.pi - θ)) := by fun_prop
    have hw2 : Continuous (fun θ => w (Real.pi / 2 - θ)) := by fun_prop
    simp only [f, w] at hmean ⊢
    rw [intervalIntegral.integral_congr (fun θ _ => hrect θ)]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add
      (f := fun θ => w (Real.pi - θ)) (g := fun θ => w (Real.pi / 2 - θ))
      (hw1.intervalIntegrable 0 (Real.pi / 2))
      (hw2.intervalIntegrable 0 (Real.pi / 2))]
  have hfirstIntegral :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), w (Real.pi - θ)) =
        ∫ θ in (Real.pi / 2)..Real.pi, w θ := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have hsecondIntegral :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), w (Real.pi / 2 - θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have hsplit :
      (∫ θ in (Real.pi / 2)..Real.pi, w θ) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ =
          ∫ θ in (0 : ℝ)..Real.pi, w θ := by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hwcont.intervalIntegrable 0 (Real.pi / 2))
      (hwcont.intervalIntegrable (Real.pi / 2) Real.pi)
  calc
    (∑ i, ‖V (i + 1) - V i‖) = (1 / 2 : ℝ) *
        (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) := by rw [hmean]; ring
    _ = (∫ θ in (0 : ℝ)..(Real.pi / 2), w (Real.pi - θ)) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), w (Real.pi / 2 - θ) := by rw [hfrepr]; ring
    _ = ∫ θ in (0 : ℝ)..Real.pi, w θ := by rw [hfirstIntegral, hsecondIntegral, hsplit]

/-- The width of two pointwise-close configurations differs by at most twice
their pointwise displacement in every direction. -/
theorem widthFn_abs_sub_le_of_pointwise_close
    {V W : Fin n → Point2D} {ε : ℝ}
    (hclose : ∀ i, ‖V i - W i‖ ≤ ε) (θ : ℝ) :
    |widthFn V (Real.cos θ) (Real.sin θ) -
      widthFn W (Real.cos θ) (Real.sin θ)| ≤ 2 * ε := by
  have hdir : ‖Point2D.mk (Real.cos θ) (Real.sin θ)‖ = 1 := by
    simpa [Real.cos_neg, Real.sin_neg] using (rotated_coefficient_norms (-θ)).1
  have hneg : Point2D.mk (-(Real.cos θ)) (-(Real.sin θ)) =
      -Point2D.mk (Real.cos θ) (Real.sin θ) := by
    apply Point2D.ext <;> simp
  have hdirNeg : ‖Point2D.mk (-(Real.cos θ)) (-(Real.sin θ))‖ = 1 := by
    rw [hneg, norm_neg, hdir]
  have hplus := supportFn_abs_sub_le_of_pointwise_close hdir hclose
  have hminus := supportFn_abs_sub_le_of_pointwise_close hdirNeg hclose
  unfold widthFn
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hplus, abs_le.mp hminus]

/-- The rotated width of any nonempty finite point configuration is
continuous in its angle. -/
theorem continuous_widthFn_trig (V : Fin n → Point2D) :
    Continuous (fun θ => widthFn V (Real.cos θ) (Real.sin θ)) := by
  dsimp [widthFn]
  have hplus : Continuous (fun θ => supportFn V (Real.cos θ) (Real.sin θ)) := by
    unfold supportFn
    apply Continuous.finset_sup'_apply univ_nonempty
    intro i hi
    dsimp [lf]
    fun_prop
  have hminus : Continuous (fun θ => supportFn V (-Real.cos θ) (-Real.sin θ)) := by
    unfold supportFn
    apply Continuous.finset_sup'_apply univ_nonempty
    intro i hi
    dsimp [lf]
    fun_prop
  exact hplus.add hminus

/-- The integral of the rotated widths changes by at most `2πε` when
corresponding points move by at most `ε`. This estimate does not require the
convex hulls to keep the same cyclic vertex order. -/
theorem integral_width_abs_sub_le_of_pointwise_close
    {V W : Fin n → Point2D} {ε : ℝ}
    (hclose : ∀ i, ‖V i - W i‖ ≤ ε) :
    |(∫ θ in (0 : ℝ)..Real.pi, widthFn V (Real.cos θ) (Real.sin θ)) -
      ∫ θ in (0 : ℝ)..Real.pi, widthFn W (Real.cos θ) (Real.sin θ)| ≤
        2 * ε * Real.pi := by
  let wV : ℝ → ℝ := fun θ => widthFn V (Real.cos θ) (Real.sin θ)
  let wW : ℝ → ℝ := fun θ => widthFn W (Real.cos θ) (Real.sin θ)
  have hwV : Continuous wV := continuous_widthFn_trig V
  have hwW : Continuous wW := continuous_widthFn_trig W
  have hsub : (∫ θ in (0 : ℝ)..Real.pi, wV θ) -
      ∫ θ in (0 : ℝ)..Real.pi, wW θ =
        ∫ θ in (0 : ℝ)..Real.pi, (wV θ - wW θ) := by
    symm
    exact intervalIntegral.integral_sub
      (hwV.intervalIntegrable 0 Real.pi) (hwW.intervalIntegrable 0 Real.pi)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := Real.pi) (C := 2 * ε) (fun θ hθ => by
      rw [Real.norm_eq_abs]
      exact widthFn_abs_sub_le_of_pointwise_close hclose θ)
  calc
    |(∫ θ in (0 : ℝ)..Real.pi, wV θ) -
        ∫ θ in (0 : ℝ)..Real.pi, wW θ| =
          ‖∫ θ in (0 : ℝ)..Real.pi, (wV θ - wW θ)‖ := by
            rw [hsub, Real.norm_eq_abs]
    _ ≤ 2 * ε * Real.pi := by
      simpa [abs_of_pos Real.pi_pos] using hnorm

/-- Cauchy's formula makes perimeter Lipschitz under pointwise perturbations
when both configurations have the same strictly convex cyclic order. -/
theorem strictlyConvexSeq_perimeter_abs_sub_le_of_pointwise_close
    {V W : Fin n → Point2D} {ε : ℝ}
    (hn : 3 ≤ n) (hV : StrictlyConvexSeq V) (hW : StrictlyConvexSeq W)
    (hclose : ∀ i, ‖V i - W i‖ ≤ ε) :
    |(∑ i, ‖V (i + 1) - V i‖) - (∑ i, ‖W (i + 1) - W i‖)| ≤
      2 * ε * Real.pi := by
  let wV : ℝ → ℝ := fun θ => widthFn V (Real.cos θ) (Real.sin θ)
  let wW : ℝ → ℝ := fun θ => widthFn W (Real.cos θ) (Real.sin θ)
  have hwV : Continuous wV := by
    dsimp [wV, widthFn]
    have hplus : Continuous (fun θ => supportFn V (Real.cos θ) (Real.sin θ)) := by
      unfold supportFn
      apply Continuous.finset_sup'_apply univ_nonempty
      intro i hi
      dsimp [lf]
      fun_prop
    have hminus : Continuous (fun θ => supportFn V (-Real.cos θ) (-Real.sin θ)) := by
      unfold supportFn
      apply Continuous.finset_sup'_apply univ_nonempty
      intro i hi
      dsimp [lf]
      fun_prop
    exact hplus.add hminus
  have hwW : Continuous wW := by
    dsimp [wW, widthFn]
    have hplus : Continuous (fun θ => supportFn W (Real.cos θ) (Real.sin θ)) := by
      unfold supportFn
      apply Continuous.finset_sup'_apply univ_nonempty
      intro i hi
      dsimp [lf]
      fun_prop
    have hminus : Continuous (fun θ => supportFn W (-Real.cos θ) (-Real.sin θ)) := by
      unfold supportFn
      apply Continuous.finset_sup'_apply univ_nonempty
      intro i hi
      dsimp [lf]
      fun_prop
    exact hplus.add hminus
  have hperimV := strictlyConvexSeq_perimeter_eq_integral_width hn hV
  have hperimW := strictlyConvexSeq_perimeter_eq_integral_width hn hW
  have hsub : (∫ θ in (0 : ℝ)..Real.pi, wV θ) -
      ∫ θ in (0 : ℝ)..Real.pi, wW θ =
        ∫ θ in (0 : ℝ)..Real.pi, (wV θ - wW θ) := by
    symm
    exact intervalIntegral.integral_sub
      (hwV.intervalIntegrable 0 Real.pi) (hwW.intervalIntegrable 0 Real.pi)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := Real.pi) (C := 2 * ε) (fun θ hθ => by
      rw [Real.norm_eq_abs]
      exact widthFn_abs_sub_le_of_pointwise_close hclose θ)
  have hperimDiff :
      (∑ i, ‖V (i + 1) - V i‖) - (∑ i, ‖W (i + 1) - W i‖) =
        ∫ θ in (0 : ℝ)..Real.pi, (wV θ - wW θ) := by
    rw [hperimV, hperimW, hsub]
  calc
    |(∑ i, ‖V (i + 1) - V i‖) - (∑ i, ‖W (i + 1) - W i‖)| =
        ‖∫ θ in (0 : ℝ)..Real.pi, (wV θ - wW θ)‖ := by
          rw [hperimDiff, Real.norm_eq_abs]
    _ ≤ 2 * ε * Real.pi := by
      simpa [abs_of_pos Real.pi_pos] using hnorm

/-- The Euclidean perimeter of a strictly convex polygon contained in a disk
of radius `ρ` is at most the circumference of that disk. The proof averages
the perimeters of its rotated bounding rectangles. -/
theorem strictlyConvexSeq_perimeter_le_two_pi_mul_radius
    {V : Fin n → Point2D} (hn : 3 ≤ n) (hVconv : StrictlyConvexSeq V)
    {ρ : ℝ} (hV : ∀ i, ‖V i‖ ≤ ρ) :
    ∑ i, ‖V (i + 1) - V i‖ ≤ 2 * Real.pi * ρ := by
  let edges : Fin n → Point2D := fun i => V (i + 1) - V i
  let f : ℝ → ℝ := fun θ => ∑ i,
    (|lf (Real.cos θ) (-Real.sin θ) (edges i)| +
      |lf (Real.sin θ) (Real.cos θ) (edges i)|)
  have hcontinuous : Continuous f := by
    dsimp [f, edges, lf]
    fun_prop
  have hbound (θ : ℝ) : f θ ≤ 8 * ρ := by
    have hwidth := rotated_widthFn_le_two_mul_radius hV θ
    have hrect := rect_perimeter_eq hn hVconv (Real.cos θ) (-Real.sin θ)
    have hsum :
        f θ = ∑ i,
          (|lf (Real.cos θ) (-Real.sin θ) (V (i + 1)) -
              lf (Real.cos θ) (-Real.sin θ) (V i)| +
            |lf (Real.sin θ) (Real.cos θ) (V (i + 1)) -
              lf (Real.sin θ) (Real.cos θ) (V i)|) := by
      dsimp [f, edges]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [lf, x_sub, y_sub]
      ring_nf
    have hrect' := hrect
    simp only [neg_neg] at hrect'
    rw [hsum, hrect']
    nlinarith [hwidth.1, hwidth.2]
  have hmean := integral_rotated_l1_sum edges
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := Real.pi / 2) (by positivity)
    (hcontinuous.intervalIntegrable 0 (Real.pi / 2))
    (continuous_const.intervalIntegrable 0 (Real.pi / 2))
    (fun θ hθ => hbound θ)
  rw [hmean] at hle
  have hconst : (∫ θ in (0 : ℝ)..(Real.pi / 2), (8 * ρ : ℝ)) =
      4 * Real.pi * ρ := by
    rw [intervalIntegral.integral_const]
    simp
    ring
  rw [hconst] at hle
  nlinarith



/-- The polygon lies in the strip of the width. -/
theorem mem_strip (V : Fin n → Point2D) (α β : ℝ) (i : Fin n) :
    -supportFn V (-α) (-β) ≤ lf α β (V i) ∧ lf α β (V i) ≤ supportFn V α β := by
  have := lf_le_supportFn V (-α) (-β) i
  rw [lf_neg] at this
  exact ⟨by linarith, lf_le_supportFn V α β i⟩

theorem lf_add (α β : ℝ) (p q : Point2D) : lf α β (p + q) = lf α β p + lf α β q := by
  simp only [lf, x_add, y_add]; ring

/-- Translation adds a constant to the support function. -/
theorem supportFn_translate (V : Fin n → Point2D) (t : Point2D) (α β : ℝ) :
    supportFn (fun i => V i + t) α β = supportFn V α β + lf α β t := by
  apply le_antisymm
  · rw [supportFn_le_iff]; intro i; rw [lf_add]; linarith [lf_le_supportFn V α β i]
  · obtain ⟨M, -, hM⟩ := exists_max_image univ (fun i => lf α β (V i)) univ_nonempty
    rw [supportFn_eq_of_max (fun i => hM i (mem_univ i))]
    have := lf_le_supportFn (fun i => V i + t) α β M
    simp only [lf_add] at this; linarith

theorem widthFn_translate (V : Fin n → Point2D) (t : Point2D) (α β : ℝ) :
    widthFn (fun i => V i + t) α β = widthFn V α β := by
  unfold widthFn
  rw [supportFn_translate, supportFn_translate, lf_neg]; ring

/-- Linear maps: `h_{M V}(d) = h_V(Mᵀ d)`. -/
theorem lf_matMap (m₀₀ m₀₁ m₁₀ m₁₁ α β : ℝ) (p : Point2D) :
    lf α β (matMap m₀₀ m₀₁ m₁₀ m₁₁ p) = lf (α * m₀₀ + β * m₁₀) (α * m₀₁ + β * m₁₁) p := by
  simp only [lf, matMap, x_mk, y_mk]; ring

theorem supportFn_matMap (V : Fin n → Point2D) (m₀₀ m₀₁ m₁₀ m₁₁ α β : ℝ) :
    supportFn (fun i => matMap m₀₀ m₀₁ m₁₀ m₁₁ (V i)) α β =
      supportFn V (α * m₀₀ + β * m₁₀) (α * m₀₁ + β * m₁₁) := by
  simp only [supportFn, lf_matMap]

/-- **Rotation.** The width of the rotated polygon across a direction is the
width of the polygon across the inversely rotated direction. -/
theorem widthFn_rotate (V : Fin n → Point2D) (c s α β : ℝ) :
    widthFn (fun i => matMap c (-s) s c (V i)) α β = widthFn V (α * c + β * s) (-(α * s) + β * c) := by
  unfold widthFn
  rw [supportFn_matMap, supportFn_matMap]
  congr 2 <;> ring

/-- **Similarity.** Scaling by `r ≥ 0` scales the width. -/
theorem widthFn_scale (V : Fin n → Point2D) {r : ℝ} (hr : 0 ≤ r) (α β : ℝ) :
    widthFn (fun i => matMap r 0 0 r (V i)) α β = r * widthFn V α β := by
  have key : ∀ a b, supportFn (fun i => matMap r 0 0 r (V i)) a b = r * supportFn V a b := by
    intro a b
    rw [supportFn_matMap]
    apply le_antisymm
    · rw [supportFn_le_iff]; intro i
      have := mul_le_mul_of_nonneg_left (lf_le_supportFn V a b i) hr
      calc lf (a * r + b * 0) (a * 0 + b * r) (V i) = r * lf a b (V i) := by simp only [lf]; ring
        _ ≤ _ := this
    · obtain ⟨M, -, hM⟩ := exists_max_image univ (fun i => lf a b (V i)) univ_nonempty
      rw [supportFn_eq_of_max (fun i => hM i (mem_univ i))]
      have := lf_le_supportFn V (a * r + b * 0) (a * 0 + b * r) M
      calc r * lf a b (V M) = lf (a * r + b * 0) (a * 0 + b * r) (V M) := by simp only [lf]; ring
        _ ≤ _ := this
  unfold widthFn; rw [key, key]; ring

end ComputationalGeometry
