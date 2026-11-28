import LeanComputationalGeometry.Space3D.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Planes and half-spaces in space

`plane a b c := {x | orient3d a b c x = 0}`. Proved here:

* for affinely independent (equivalently, non-collinear) `a, b, c`, `plane a b c` is Mathlib's
  `affineSpan ℝ {a, b, c}` (`plane_eq_affineSpan`, `plane_eq_affineSpan_of_not_collinear`);
* degenerate case, recorded rather than hidden: for collinear `a, b, c` the predicate vanishes
  identically, so `plane a b c = Set.univ` (`plane_eq_univ_of_collinear`);
* the closed half-space `{x | 0 ≤ orient3d a b c x}` and the open one `{x | 0 < orient3d a b c x}`
  are convex (`convex_halfSpace`, `convex_openHalfSpace`); the closed one is closed and the open
  one is open (`isClosed_halfSpace`, `isOpen_openHalfSpace`).

Not proved: anything metric about planes (normals as unit vectors, distance to a plane).
-/

namespace ComputationalGeometry

open Set

/-- The zero set of `orient3d a b c`; for non-collinear `a, b, c`, the plane through them. -/
def plane (a b c : Point3D) : Set Point3D := {x | orient3d a b c x = 0}

/-- The closed half-space on the non-negative side of `plane a b c`. -/
def halfSpace (a b c : Point3D) : Set Point3D := {x | 0 ≤ orient3d a b c x}

/-- The open half-space on the positive side of `plane a b c`. -/
def openHalfSpace (a b c : Point3D) : Set Point3D := {x | 0 < orient3d a b c x}

theorem mem_plane_iff_coplanar (a b c x : Point3D) :
    x ∈ plane a b c ↔ Coplanar ℝ ({a, b, c, x} : Set Point3D) :=
  orient3d_eq_zero_iff_coplanar a b c x

theorem a_mem_plane (a b c : Point3D) : a ∈ plane a b c := orient3d_self₁₄ a b c
theorem b_mem_plane (a b c : Point3D) : b ∈ plane a b c := orient3d_self₂₄ a b c
theorem c_mem_plane (a b c : Point3D) : c ∈ plane a b c := orient3d_self₃₄ a b c

private theorem insert_reorder (a b c x : Point3D) :
    ({a, b, c, x} : Set Point3D) = insert x {a, b, c} := by
  ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- Degenerate case: if `a, b, c` are collinear, every point satisfies `orient3d a b c x = 0`. -/
theorem plane_eq_univ_of_collinear {a b c : Point3D} (h : Collinear ℝ ({a, b, c} : Set Point3D)) :
    plane a b c = univ := by
  ext x
  simp only [mem_univ, iff_true]
  rw [mem_plane_iff_coplanar, insert_reorder]
  exact h.coplanar_insert x

/-- For affinely independent `a, b, c`, the plane is Mathlib's affine span of the three points. -/
theorem plane_eq_affineSpan {a b c : Point3D} (h : AffineIndependent ℝ ![a, b, c]) :
    plane a b c = (affineSpan ℝ ({a, b, c} : Set Point3D) : Set Point3D) := by
  ext x
  rw [mem_plane_iff_coplanar, SetLike.mem_coe]
  constructor
  · intro hc
    by_contra hx
    rw [coplanar_iff_not_affineIndependent] at hc
    apply hc
    have ha : AffineIndependent ℝ fun y : {y : Fin 4 // y ≠ 3} => ![a, b, c, x] y := by
      rw [← affineIndependent_equiv (finSuccAboveEquiv (3 : Fin 4))]
      convert h using 1
      funext i
      fin_cases i <;> rfl
    refine ha.affineIndependent_of_notMem_span ?_
    have himg : (![a, b, c, x] '' {y | y ≠ 3}) = ({a, b, c} : Set Point3D) := by
      ext p
      simp only [mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hi
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rw [himg]
    exact hx
  · intro hx
    rw [insert_reorder, coplanar_insert_iff_of_mem_affineSpan hx]
    exact coplanar_triple ℝ a b c

/-- For non-collinear `a, b, c`, the plane is Mathlib's affine span of the three points. -/
theorem plane_eq_affineSpan_of_not_collinear {a b c : Point3D}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Point3D)) :
    plane a b c = (affineSpan ℝ ({a, b, c} : Set Point3D) : Set Point3D) :=
  plane_eq_affineSpan (affineIndependent_iff_not_collinear_set.mpr h)

/-- The closed half-space is convex. -/
theorem convex_halfSpace (a b c : Point3D) : Convex ℝ (halfSpace a b c) := by
  intro x hx y hy α β hα hβ hαβ
  obtain rfl : α = 1 - β := by linarith
  simp only [halfSpace, mem_ofPred_eq, orient3d_lineMap] at hx hy ⊢
  nlinarith [mul_nonneg hα hx, mul_nonneg hβ hy]

/-- The open half-space is convex. -/
theorem convex_openHalfSpace (a b c : Point3D) : Convex ℝ (openHalfSpace a b c) := by
  intro x hx y hy α β hα hβ hαβ
  obtain rfl : α = 1 - β := by linarith
  simp only [openHalfSpace, mem_ofPred_eq, orient3d_lineMap] at hx hy ⊢
  rcases hβ.lt_or_eq with hβ' | rfl
  · nlinarith [mul_nonneg hα hx.le, mul_pos hβ' hy]
  · simpa using hx

/-- The plane is convex. -/
theorem convex_plane (a b c : Point3D) : Convex ℝ (plane a b c) := by
  intro x hx y hy α β hα hβ hαβ
  obtain rfl : α = 1 - β := by linarith
  simp only [plane, mem_ofPred_eq, orient3d_lineMap] at hx hy ⊢
  rw [hx, hy]; ring

theorem isClosed_halfSpace (a b c : Point3D) : IsClosed (halfSpace a b c) :=
  isClosed_le continuous_const (continuous_orient3d a b c)

theorem isOpen_openHalfSpace (a b c : Point3D) : IsOpen (openHalfSpace a b c) :=
  isOpen_lt continuous_const (continuous_orient3d a b c)

theorem isClosed_plane (a b c : Point3D) : IsClosed (plane a b c) :=
  isClosed_eq (continuous_orient3d a b c) continuous_const

end ComputationalGeometry
