import LeanComputationalGeometry.Space3D.Exact
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination

/-!
# Tetrahedra and the point-in-tetrahedron test

The closed tetrahedron with vertices `a, b, c, d` is Mathlib's `convexHull ℝ {a, b, c, d}`.

Proved here:

* barycentric coordinates as `orient3d` ratios: with `V = orient3d a b c d ≠ 0`,
  `λa = orient3d p b c d / V`, `λb = orient3d a p c d / V`, `λc = orient3d a b p d / V`,
  `λd = orient3d a b c p / V` satisfy `Σ λᵢ = 1` (`bary_sum`) and `Σ λᵢ • vᵢ = p`
  (`bary_smul_sum`); the unnormalised identities hold for every `V` (`orient3d_sum`,
  `orient3d_smul_sum`);
* for a positively oriented tetrahedron (`0 < orient3d a b c d`),
  `p ∈ convexHull ℝ {a, b, c, d} ↔ TetraContainsTest a b c d p`, the four sign conditions
  (`mem_convexHull_iff_tetraContainsTest`), and its integer version
  (`mem_convexHull_iff_tetraContainsTestI`).

Not covered: degenerate (coplanar) tetrahedra. There `V = 0`, and for a point `p` of the common
plane all four face orientations vanish, so the test accepts the whole (unbounded) plane while the
hull is a bounded polygon; `Examples/Space3D.lean` records an integer instance. Negatively oriented
tetrahedra are handled by swapping two vertices (`orient3d_swap₁₂`), not by a separate theorem.
-/

namespace ComputationalGeometry

open Set Point3D

/-- The four orientations of `p` against the faces sum to the tetrahedron's orientation. -/
theorem orient3d_sum (a b c d p : Point3D) :
    orient3d p b c d + orient3d a p c d + orient3d a b p d + orient3d a b c p =
      orient3d a b c d := by
  simp only [orient3d_def]; ring

/-- Unnormalised barycentric identity. -/
theorem orient3d_smul_sum (a b c d p : Point3D) :
    orient3d p b c d • a + orient3d a p c d • b + orient3d a b p d • c + orient3d a b c p • d =
      orient3d a b c d • p := by
  apply Point3D.ext <;>
  · simp only [orient3d_def, x_add, y_add, z_add, x_smul, y_smul, z_smul]
    ring

/-- The barycentric coordinates sum to one. -/
theorem bary_sum {a b c d : Point3D} (h : orient3d a b c d ≠ 0) (p : Point3D) :
    orient3d p b c d / orient3d a b c d + orient3d a p c d / orient3d a b c d +
      orient3d a b p d / orient3d a b c d + orient3d a b c p / orient3d a b c d = 1 := by
  rw [← add_div, ← add_div, ← add_div, orient3d_sum, div_self h]

/-- The barycentric coordinates weight the vertices to give the point. -/
theorem bary_smul_sum {a b c d : Point3D} (h : orient3d a b c d ≠ 0) (p : Point3D) :
    (orient3d p b c d / orient3d a b c d) • a + (orient3d a p c d / orient3d a b c d) • b +
      (orient3d a b p d / orient3d a b c d) • c + (orient3d a b c p / orient3d a b c d) • d =
      p := by
  apply smul_right_injective _ h
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ h]
  exact orient3d_smul_sum a b c d p

/-- The four sign conditions of the point-in-tetrahedron test. -/
def TetraContainsTest (a b c d p : Point3D) : Prop :=
  0 ≤ orient3d p b c d ∧ 0 ≤ orient3d a p c d ∧ 0 ≤ orient3d a b p d ∧ 0 ≤ orient3d a b c p

private theorem convex_nonneg_of_affine {f : Point3D → ℝ}
    (hf : ∀ p q : Point3D, ∀ t : ℝ, f ((1 - t) • p + t • q) = (1 - t) * f p + t * f q) :
    Convex ℝ {x | 0 ≤ f x} := by
  intro x hx y hy α β hα hβ hαβ
  obtain rfl : α = 1 - β := by linarith
  simp only [mem_ofPred_eq, hf] at hx hy ⊢
  nlinarith [mul_nonneg hα hx, mul_nonneg hβ hy]

/-- For a positively oriented tetrahedron, a point is in it exactly when the four face
orientations are non-negative. -/
theorem mem_convexHull_iff_tetraContainsTest {a b c d : Point3D} (h : 0 < orient3d a b c d)
    (p : Point3D) :
    p ∈ convexHull ℝ ({a, b, c, d} : Set Point3D) ↔ TetraContainsTest a b c d p := by
  set S : Set Point3D := {a, b, c, d}
  constructor
  · intro hp
    have key : ∀ f : Point3D → ℝ,
        (∀ p q : Point3D, ∀ t : ℝ, f ((1 - t) • p + t • q) = (1 - t) * f p + t * f q) →
        0 ≤ f a → 0 ≤ f b → 0 ≤ f c → 0 ≤ f d → 0 ≤ f p := by
      intro f hf ha hb hc hd
      refine convexHull_min (t := {x | 0 ≤ f x}) ?_ (convex_nonneg_of_affine hf) hp
      simp only [S, insert_subset_iff, singleton_subset_iff, mem_ofPred_eq]
      exact ⟨ha, hb, hc, hd⟩
    refine ⟨key (fun x => orient3d x b c d) ?_ ?_ ?_ ?_ ?_,
      key (fun x => orient3d a x c d) ?_ ?_ ?_ ?_ ?_,
      key (fun x => orient3d a b x d) ?_ ?_ ?_ ?_ ?_,
      key (fun x => orient3d a b c x) ?_ ?_ ?_ ?_ ?_⟩ <;>
    first
    | (intro p q t; simp only [orient3d_def, x_add, y_add, z_add, x_smul, y_smul, z_smul]; ring)
    | (simp only [orient3d_self₁₂, orient3d_self₁₃, orient3d_self₁₄, orient3d_self₂₃,
        orient3d_self₂₄, orient3d_self₃₄, le_refl])
    | exact h.le
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    set V := orient3d a b c d
    have hV : V ≠ 0 := h.ne'
    rw [← bary_smul_sum hV p]
    have := (convex_convexHull ℝ S).sum_mem (t := Finset.univ)
      (w := ![orient3d p b c d / V, orient3d a p c d / V, orient3d a b p d / V,
        orient3d a b c p / V])
      (z := ![a, b, c, d]) ?_ ?_ ?_
    · simpa [Fin.sum_univ_four, add_assoc] using this
    · intro i _
      fin_cases i <;> simp <;> positivity
    · simpa [Fin.sum_univ_four, add_assoc] using bary_sum hV p
    · intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp [S])

/-! ## Integer version -/

/-- The integer point-in-tetrahedron test. -/
def tetraContainsTestI (a b c d p : IPoint3) : Bool :=
  decide (0 ≤ orient3dI p b c d ∧ 0 ≤ orient3dI a p c d ∧ 0 ≤ orient3dI a b p d ∧
    0 ≤ orient3dI a b c p)

theorem tetraContainsTest_iff_tetraContainsTestI (a b c d p : IPoint3) :
    TetraContainsTest a.toPoint3D b.toPoint3D c.toPoint3D d.toPoint3D p.toPoint3D ↔
      tetraContainsTestI a b c d p = true := by
  simp only [TetraContainsTest, tetraContainsTestI, orient3d_toPoint3D, decide_eq_true_eq]
  norm_cast

/-- For a positively oriented integer tetrahedron, the integer test decides membership. -/
theorem mem_convexHull_iff_tetraContainsTestI {a b c d : IPoint3} (h : 0 < orient3dI a b c d)
    (p : IPoint3) :
    p.toPoint3D ∈ convexHull ℝ ({a.toPoint3D, b.toPoint3D, c.toPoint3D, d.toPoint3D} :
      Set Point3D) ↔ tetraContainsTestI a b c d p = true := by
  have h' : 0 < orient3d a.toPoint3D b.toPoint3D c.toPoint3D d.toPoint3D := by
    rw [orient3d_toPoint3D]; exact_mod_cast h
  rw [mem_convexHull_iff_tetraContainsTest h', tetraContainsTest_iff_tetraContainsTestI]

end ComputationalGeometry
