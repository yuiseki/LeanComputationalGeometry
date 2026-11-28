import LeanComputationalGeometry.Space3D.Exact
import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# The in-sphere predicate

`insphere a b c d e` is the lifted 4×4 determinant with rows `(p - e, ‖p - e‖²)` for
`p = a, b, c, d`, written as its Laplace expansion along the lifted column, each 3×3 minor being an
`orient3d` (`insphere`). Proved here:

* translation invariance (`insphere_add_vec`);
* the integer version and its cast theorem (`insphereI`, `insphere_toPoint3D`);
* the geometric meaning, for *every* sphere through `a, b, c, d` with centre `o` and radius `r`:
  `insphere a b c d e = orient3d a b c d * (r ^ 2 - dist e o ^ 2)` (`insphere_eq_of_dist_eq`);
* hence, for a positively oriented tetrahedron, `0 < insphere ↔ dist e o < r`,
  `insphere = 0 ↔ dist e o = r`, `insphere < 0 ↔ r < dist e o` (`insphere_pos_iff`,
  `insphere_eq_zero_iff`, `insphere_neg_iff`), where such a sphere always exists
  (`exists_circumsphere`, from Mathlib's `Affine.Simplex.circumsphere`);
* `orient3d a b c d ≠ 0 → (insphere a b c d e = 0 ↔ Cospherical {a, b, c, d, e})`
  (`insphere_eq_zero_iff_cospherical`); the direction `Cospherical → insphere = 0` holds without
  the hypothesis (`insphere_eq_zero_of_cospherical`).

It equals Mathlib's `Matrix.det` of the lifted matrix with rows `(‖p - e‖², p - e)`
(`insphere_eq_det`). Degenerate case: if
`a, b, c, d` are coplanar, `orient3d a b c d = 0` and `insphere` may vanish for points `e` that are
not on any common sphere; the theorems above then say nothing.
-/

namespace ComputationalGeometry

open Point3D

/-- The squared Euclidean norm, in coordinates. -/
def nsq (v : Point3D) : ℝ := v.x ^ 2 + v.y ^ 2 + v.z ^ 2

theorem dist_sq_eq_nsq (p q : Point3D) : dist p q ^ 2 = nsq (p - q) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [nsq, Real.dist_eq, sq_abs, x_sub, y_sub, z_sub]
  rfl

/-- The in-sphere determinant: the Laplace expansion, along the lifted column, of the 4×4
determinant with rows `(p - e, ‖p - e‖²)`, `p = a, b, c, d`. -/
noncomputable def insphere (a b c d e : Point3D) : ℝ :=
  orient3d e b c d * nsq (a - e) - orient3d e a c d * nsq (b - e) +
    orient3d e a b d * nsq (c - e) - orient3d e a b c * nsq (d - e)

/-- The lifted row `(‖p - e‖², p - e)` of the in-sphere matrix. -/
noncomputable def liftRow (p e : Point3D) : Fin 4 → ℝ :=
  ![nsq (p - e), (p - e).x, (p - e).y, (p - e).z]

set_option maxRecDepth 8000 in
/-- `insphere` is the determinant of the lifted 4×4 matrix with rows `(‖p - e‖², p - e)`. -/
theorem insphere_eq_det (a b c d e : Point3D) : insphere a b c d e =
    Matrix.det (Matrix.of ![liftRow a e, liftRow b e, liftRow c e, liftRow d e]) := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply]
  have h0 : (Fin.succAbove (3 : Fin 4) 0, Fin.succAbove (3 : Fin 4) 1,
      Fin.succAbove (3 : Fin 4) 2) = (0, 1, 2) := rfl
  have h1 : (Fin.succAbove (0 : Fin 4) 0, Fin.succAbove (0 : Fin 4) 1,
      Fin.succAbove (0 : Fin 4) 2) = (1, 2, 3) := rfl
  have h2 : (Fin.succAbove (1 : Fin 4) 0, Fin.succAbove (1 : Fin 4) 1,
      Fin.succAbove (1 : Fin 4) 2) = (0, 2, 3) := rfl
  have h3 : (Fin.succAbove (2 : Fin 4) 0, Fin.succAbove (2 : Fin 4) 1,
      Fin.succAbove (2 : Fin 4) 2) = (0, 1, 3) := rfl
  have hs : (Fin.succ (0 : Fin 3), Fin.succ (1 : Fin 3), Fin.succ (2 : Fin 3)) =
      ((1 : Fin 4), (2 : Fin 4), (3 : Fin 4)) := rfl
  simp only [Prod.mk.injEq] at h0 h1 h2 h3 hs
  simp only [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1,
    h3.2.2, hs.1, hs.2.1, hs.2.2]
  simp only [liftRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [insphere, orient3d_def, nsq, x_sub, y_sub, z_sub, v0, v1, v2, v3]
  ring

/-- Translation keeps the in-sphere determinant. -/
theorem insphere_add_vec (a b c d e v : Point3D) :
    insphere (a + v) (b + v) (c + v) (d + v) (e + v) = insphere a b c d e := by
  simp only [insphere, nsq, orient3d_def, x_add, y_add, z_add, x_sub, y_sub, z_sub]
  ring

/-- **Geometric meaning.** For any sphere (centre `o`, radius `r`) through `a, b, c, d`,
`insphere a b c d e = orient3d a b c d * (r ^ 2 - dist e o ^ 2)`. -/
theorem insphere_eq_of_dist_eq {a b c d o : Point3D} {r : ℝ} (ha : dist a o = r)
    (hb : dist b o = r) (hc : dist c o = r) (hd : dist d o = r) (e : Point3D) :
    insphere a b c d e = orient3d a b c d * (r ^ 2 - dist e o ^ 2) := by
  have ha' := dist_sq_eq_nsq a o
  have hb' := dist_sq_eq_nsq b o
  have hc' := dist_sq_eq_nsq c o
  have hd' := dist_sq_eq_nsq d o
  rw [ha] at ha'; rw [hb] at hb'; rw [hc] at hc'; rw [hd] at hd'
  rw [dist_sq_eq_nsq]
  linear_combination (norm := skip)
    (-orient3d e b c d) * ha' + orient3d e a c d * hb' - orient3d e a b d * hc' +
      orient3d e a b c * hd'
  simp only [insphere, nsq, orient3d_def, x_sub, y_sub, z_sub]
  ring

/-- Four affinely independent points lie on a sphere (Mathlib's circumsphere). -/
theorem exists_circumsphere {a b c d : Point3D} (h : orient3d a b c d ≠ 0) :
    ∃ (o : Point3D) (r : ℝ), dist a o = r ∧ dist b o = r ∧ dist c o = r ∧ dist d o = r := by
  rw [orient3d_ne_zero_iff_affineIndependent] at h
  let s : Affine.Simplex ℝ Point3D 3 := ⟨![a, b, c, d], h⟩
  exact ⟨s.circumcenter, s.circumradius, s.dist_circumcenter_eq_circumradius 0,
    s.dist_circumcenter_eq_circumradius 1, s.dist_circumcenter_eq_circumradius 2,
    s.dist_circumcenter_eq_circumradius 3⟩

section Sign

variable {a b c d o : Point3D} {r : ℝ} (hV : 0 < orient3d a b c d) (ha : dist a o = r)
  (hb : dist b o = r) (hc : dist c o = r) (hd : dist d o = r) (e : Point3D)
include hV ha hb hc hd

/-- For a positively oriented tetrahedron, `insphere > 0` exactly inside the circumsphere. -/
theorem insphere_pos_iff : 0 < insphere a b c d e ↔ dist e o < r := by
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  rw [insphere_eq_of_dist_eq ha hb hc hd, mul_pos_iff_of_pos_left hV, sub_pos,
    sq_lt_sq₀ dist_nonneg hr]

/-- For a positively oriented tetrahedron, `insphere = 0` exactly on the circumsphere. -/
theorem insphere_eq_zero_iff : insphere a b c d e = 0 ↔ dist e o = r := by
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  rw [insphere_eq_of_dist_eq ha hb hc hd, mul_eq_zero, or_iff_right hV.ne', sub_eq_zero,
    eq_comm, sq_eq_sq₀ dist_nonneg hr]

/-- For a positively oriented tetrahedron, `insphere < 0` exactly outside the circumsphere. -/
theorem insphere_neg_iff : insphere a b c d e < 0 ↔ r < dist e o := by
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  rw [insphere_eq_of_dist_eq ha hb hc hd, mul_neg_iff, sub_neg, sub_pos]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact (sq_lt_sq₀ hr dist_nonneg).mp h
    · exact absurd h (not_lt.mpr hV.le)
  · intro h
    exact Or.inl ⟨hV, (sq_lt_sq₀ hr dist_nonneg).mpr h⟩

end Sign

/-- Five cospherical points have vanishing in-sphere determinant (no non-degeneracy needed). -/
theorem insphere_eq_zero_of_cospherical {a b c d e : Point3D}
    (h : EuclideanGeometry.Cospherical ({a, b, c, d, e} : Set Point3D)) :
    insphere a b c d e = 0 := by
  obtain ⟨o, r, hr⟩ := h
  rw [insphere_eq_of_dist_eq (hr a (by simp)) (hr b (by simp)) (hr c (by simp)) (hr d (by simp)),
    hr e (by simp), sub_self, mul_zero]

/-- For a nondegenerate tetrahedron, `insphere` vanishes exactly when the five points are
cospherical. -/
theorem insphere_eq_zero_iff_cospherical {a b c d : Point3D} (h : orient3d a b c d ≠ 0)
    (e : Point3D) :
    insphere a b c d e = 0 ↔ EuclideanGeometry.Cospherical ({a, b, c, d, e} : Set Point3D) := by
  refine ⟨fun h0 => ?_, insphere_eq_zero_of_cospherical⟩
  obtain ⟨o, r, ha, hb, hc, hd⟩ := exists_circumsphere h
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  rw [insphere_eq_of_dist_eq ha hb hc hd, mul_eq_zero, or_iff_right h, sub_eq_zero, eq_comm,
    sq_eq_sq₀ dist_nonneg hr] at h0
  refine ⟨o, r, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro p (rfl | rfl | rfl | rfl | rfl) <;> assumption

/-! ## Integer version -/

/-- The squared norm of the difference of two integer points. -/
def nsqI (p q : IPoint3) : Int := (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2

/-- The integer in-sphere determinant. -/
def insphereI (a b c d e : IPoint3) : Int :=
  orient3dI e b c d * nsqI a e - orient3dI e a c d * nsqI b e +
    orient3dI e a b d * nsqI c e - orient3dI e a b c * nsqI d e

theorem insphere_toPoint3D (a b c d e : IPoint3) :
    insphere a.toPoint3D b.toPoint3D c.toPoint3D d.toPoint3D e.toPoint3D =
      (insphereI a b c d e : ℝ) := by
  simp only [insphere, insphereI, orient3d_toPoint3D, nsq, nsqI, x_sub, y_sub, z_sub,
    IPoint3.x_toPoint3D, IPoint3.y_toPoint3D, IPoint3.z_toPoint3D]
  push_cast
  ring

end ComputationalGeometry
