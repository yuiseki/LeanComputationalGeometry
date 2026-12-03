import LeanComputationalGeometry.Point
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Polar coordinates for planar configurations -/

namespace ComputationalGeometry

/-- Identify a planar point with the complex number having the same coordinates. -/
noncomputable def Point2D.toComplex (p : Point2D) : ℂ := p.x + p.y * Complex.I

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
