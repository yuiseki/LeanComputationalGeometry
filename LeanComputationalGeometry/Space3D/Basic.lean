import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Points in space and the 3-D orientation predicate

Space is Mathlib's `EuclideanSpace ℝ (Fin 3)`; `Point3D` is a reducible abbreviation of it, not a
new type. `Point3D.x`, `Point3D.y`, `Point3D.z` read the coordinates and `Point3D.toVec` is the
underlying `Fin 3 → ℝ` (`WithLp.ofLp`), on which Mathlib's cross product `⨯₃` lives.

`orient3d a b c d` is the scalar triple product `(b - a) ⬝ᵥ ((c - a) ⨯₃ (d - a))`. Proved here:

* it is the determinant of the 3×3 matrix with rows `b - a, c - a, d - a` (`orient3d_eq_det`), and
  an explicit polynomial in the coordinates (`orient3d_def`);
* swapping two arguments negates it, even permutations keep it (`orient3d_swap₁₂`, ...);
* translation invariance (`orient3d_add_vec`) and affinity in the last argument
  (`orient3d_lineMap`);
* with `cross3` (Mathlib's `⨯₃` on `Point3D`), `orient3d a b c d = ⟪(b - a) × (c - a), d - a⟫`
  (`orient3d_eq_inner_cross3`); at the origin, `orient3d 0 a b c = det ![a, b, c] = ⟪a × b, c⟫`
  (`orient3d_origin`, `orient3d_origin_eq_triple`, `orient3d_origin_eq_inner`), whose sign says on
  which side of the plane through `0` spanned by `a, b` the point `c` lies;
* `orient3d a b c d ≠ 0 ↔ AffineIndependent ℝ ![a, b, c, d]`
  (`orient3d_ne_zero_iff_affineIndependent`) and
  `orient3d a b c d = 0 ↔ Coplanar ℝ {a, b, c, d}` (`orient3d_eq_zero_iff_coplanar`).

`signedVolume a b c d := orient3d a b c d / 6` is a *definition*: the statement that its absolute
value is the Lebesgue measure of the tetrahedron is not proved here.
-/

namespace ComputationalGeometry

open Matrix

/-- A point of space: Mathlib's `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Point3D := EuclideanSpace ℝ (Fin 3)

example : Point3D = EuclideanSpace ℝ (Fin 3) := by with_reducible rfl

namespace Point3D

/-- The point with coordinates `(x, y, z)`. -/
noncomputable def mk (x y z : ℝ) : Point3D := !₂[x, y, z]

/-- The first coordinate. -/
def x (p : Point3D) : ℝ := p 0
/-- The second coordinate. -/
def y (p : Point3D) : ℝ := p 1
/-- The third coordinate. -/
def z (p : Point3D) : ℝ := p 2

/-- The underlying coordinate vector, on which `Matrix.crossProduct` acts. -/
def toVec (p : Point3D) : Fin 3 → ℝ := WithLp.equiv 2 (Fin 3 → ℝ) p

@[simp] theorem x_mk (x y z : ℝ) : (mk x y z).x = x := rfl
@[simp] theorem y_mk (x y z : ℝ) : (mk x y z).y = y := rfl
@[simp] theorem z_mk (x y z : ℝ) : (mk x y z).z = z := rfl

@[simp] theorem x_add (p q : Point3D) : (p + q).x = p.x + q.x := rfl
@[simp] theorem y_add (p q : Point3D) : (p + q).y = p.y + q.y := rfl
@[simp] theorem z_add (p q : Point3D) : (p + q).z = p.z + q.z := rfl
@[simp] theorem x_sub (p q : Point3D) : (p - q).x = p.x - q.x := rfl
@[simp] theorem y_sub (p q : Point3D) : (p - q).y = p.y - q.y := rfl
@[simp] theorem z_sub (p q : Point3D) : (p - q).z = p.z - q.z := rfl
@[simp] theorem x_neg (p : Point3D) : (-p).x = -p.x := rfl
@[simp] theorem y_neg (p : Point3D) : (-p).y = -p.y := rfl
@[simp] theorem z_neg (p : Point3D) : (-p).z = -p.z := rfl
@[simp] theorem x_smul (c : ℝ) (p : Point3D) : (c • p).x = c * p.x := rfl
@[simp] theorem y_smul (c : ℝ) (p : Point3D) : (c • p).y = c * p.y := rfl
@[simp] theorem z_smul (c : ℝ) (p : Point3D) : (c • p).z = c * p.z := rfl
@[simp] theorem x_zero : (0 : Point3D).x = 0 := rfl
@[simp] theorem y_zero : (0 : Point3D).y = 0 := rfl
@[simp] theorem z_zero : (0 : Point3D).z = 0 := rfl

@[simp] theorem toVec_zero' (p : Point3D) : p.toVec 0 = p.x := rfl
@[simp] theorem toVec_one' (p : Point3D) : p.toVec 1 = p.y := rfl
@[simp] theorem toVec_two' (p : Point3D) : p.toVec 2 = p.z := rfl

theorem toVec_sub (p q : Point3D) : (p - q).toVec = p.toVec - q.toVec := rfl

/-- A point is determined by its coordinates. -/
@[ext] theorem ext {p q : Point3D} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

@[simp] theorem mk_x_y_z (p : Point3D) : mk p.x p.y p.z = p := ext rfl rfl rfl

end Point3D

open Point3D

/-! ## The orientation of four points -/

/-- The orientation of `a, b, c, d`: the scalar triple product of `b - a`, `c - a`, `d - a`. It is
positive when `b - a, c - a, d - a` form a right-handed frame, i.e. when `a, b, c` appear
counterclockwise seen from `d` (`orient3d 0 e₁ e₂ e₃ = 1`). This is the opposite sign to
Shewchuk's `orient3d`. -/
noncomputable def orient3d (a b c d : Point3D) : ℝ :=
  (b - a).toVec ⬝ᵥ ((c - a).toVec ⨯₃ (d - a).toVec)

/-- `orient3d` written out in coordinates. -/
theorem orient3d_def (a b c d : Point3D) :
    orient3d a b c d =
      (b.x - a.x) * ((c.y - a.y) * (d.z - a.z) - (c.z - a.z) * (d.y - a.y)) +
      (b.y - a.y) * ((c.z - a.z) * (d.x - a.x) - (c.x - a.x) * (d.z - a.z)) +
      (b.z - a.z) * ((c.x - a.x) * (d.y - a.y) - (c.y - a.y) * (d.x - a.x)) := by
  simp only [orient3d, cross_apply, vec3_dotProduct]
  simp

/-- `orient3d` is the determinant of the matrix with rows `b - a`, `c - a`, `d - a`. -/
theorem orient3d_eq_det (a b c d : Point3D) :
    orient3d a b c d = Matrix.det ![(b - a).toVec, (c - a).toVec, (d - a).toVec] :=
  triple_product_eq_det _ _ _

/-- The signed volume of the tetrahedron `a b c d` (a definition; see the module docstring). -/
noncomputable def signedVolume (a b c d : Point3D) : ℝ := orient3d a b c d / 6

theorem orient3d_eq_six_mul_signedVolume (a b c d : Point3D) :
    orient3d a b c d = 6 * signedVolume a b c d := by
  unfold signedVolume; ring

theorem orient3d_swap₁₂ (a b c d : Point3D) : orient3d b a c d = -orient3d a b c d := by
  simp only [orient3d_def]; ring

theorem orient3d_swap₂₃ (a b c d : Point3D) : orient3d a c b d = -orient3d a b c d := by
  simp only [orient3d_def]; ring

theorem orient3d_swap₃₄ (a b c d : Point3D) : orient3d a b d c = -orient3d a b c d := by
  simp only [orient3d_def]; ring

theorem orient3d_swap₁₄ (a b c d : Point3D) : orient3d d b c a = -orient3d a b c d := by
  simp only [orient3d_def]; ring

theorem orient3d_swap₁₃ (a b c d : Point3D) : orient3d c b a d = -orient3d a b c d := by
  simp only [orient3d_def]; ring

theorem orient3d_swap₂₄ (a b c d : Point3D) : orient3d a d c b = -orient3d a b c d := by
  simp only [orient3d_def]; ring

/-- A 3-cycle of the first three arguments keeps the orientation. -/
theorem orient3d_rotate (a b c d : Point3D) : orient3d b c a d = orient3d a b c d := by
  simp only [orient3d_def]; ring

/-- The 4-cycle `(a b c d) ↦ (b c d a)` negates the orientation (it is an odd permutation). -/
theorem orient3d_cycle (a b c d : Point3D) : orient3d b c d a = -orient3d a b c d := by
  simp only [orient3d_def]; ring

@[simp] theorem orient3d_self₁₂ (a c d : Point3D) : orient3d a a c d = 0 := by
  simp only [orient3d_def]; ring

@[simp] theorem orient3d_self₁₃ (a b d : Point3D) : orient3d a b a d = 0 := by
  simp only [orient3d_def]; ring

@[simp] theorem orient3d_self₁₄ (a b c : Point3D) : orient3d a b c a = 0 := by
  simp only [orient3d_def]; ring

@[simp] theorem orient3d_self₂₃ (a b d : Point3D) : orient3d a b b d = 0 := by
  simp only [orient3d_def]; ring

@[simp] theorem orient3d_self₂₄ (a b c : Point3D) : orient3d a b c b = 0 := by
  simp only [orient3d_def]; ring

@[simp] theorem orient3d_self₃₄ (a b c : Point3D) : orient3d a b c c = 0 := by
  simp only [orient3d_def]; ring

/-- Translation keeps the orientation. -/
theorem orient3d_add_vec (a b c d v : Point3D) :
    orient3d (a + v) (b + v) (c + v) (d + v) = orient3d a b c d := by
  simp only [orient3d_def, x_add, y_add, z_add]; ring

/-- Along the line from `p` to `q`, the orientation interpolates linearly. -/
theorem orient3d_lineMap (a b c p q : Point3D) (t : ℝ) :
    orient3d a b c ((1 - t) • p + t • q) = (1 - t) * orient3d a b c p + t * orient3d a b c q := by
  simp only [orient3d_def, x_add, y_add, z_add, x_smul, y_smul, z_smul]; ring

/-- The orientation is continuous in the last point. -/
theorem continuous_orient3d (a b c : Point3D) : Continuous fun p => orient3d a b c p := by
  have hx : Continuous Point3D.x := PiLp.continuous_apply 2 _ 0
  have hy : Continuous Point3D.y := PiLp.continuous_apply 2 _ 1
  have hz : Continuous Point3D.z := PiLp.continuous_apply 2 _ 2
  simp only [orient3d_def]
  fun_prop

/-! ## Cross product on points, and the orientation at the origin -/

/-- Mathlib's cross product `⨯₃`, transported to `Point3D`. -/
noncomputable def cross3 (u v : Point3D) : Point3D := WithLp.toLp 2 (u.toVec ⨯₃ v.toVec)

@[simp] theorem x_cross3 (u v : Point3D) : (cross3 u v).x = u.y * v.z - u.z * v.y := rfl
@[simp] theorem y_cross3 (u v : Point3D) : (cross3 u v).y = u.z * v.x - u.x * v.z := rfl
@[simp] theorem z_cross3 (u v : Point3D) : (cross3 u v).z = u.x * v.y - u.y * v.x := rfl

theorem inner_eq_coords (u v : Point3D) : inner ℝ u v = u.x * v.x + u.y * v.y + u.z * v.z := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [Point3D.x, Point3D.y, Point3D.z]
  ring

/-- `orient3d` is the inner product of the normal `(b - a) × (c - a)` of the plane `a b c` with
`d - a`: its sign says on which side of that plane `d` lies. -/
theorem orient3d_eq_inner_cross3 (a b c d : Point3D) :
    orient3d a b c d = inner ℝ (cross3 (b - a) (c - a)) (d - a) := by
  rw [inner_eq_coords, orient3d_def]
  simp only [x_cross3, y_cross3, z_cross3, x_sub, y_sub, z_sub]
  ring

/-- With the origin as first point, `orient3d` is the determinant of the rows `a, b, c`. -/
theorem orient3d_origin (a b c : Point3D) :
    orient3d 0 a b c = Matrix.det ![a.toVec, b.toVec, c.toVec] := by
  rw [orient3d_eq_det]; simp [sub_zero]

/-- With the origin as first point, `orient3d` is the triple product `a ⬝ᵥ (b ⨯₃ c)`. -/
theorem orient3d_origin_eq_triple (a b c : Point3D) :
    orient3d 0 a b c = a.toVec ⬝ᵥ (b.toVec ⨯₃ c.toVec) := by
  simp [orient3d]

/-- Sign meaning at the origin: `orient3d 0 a b c = ⟪a × b, c⟫`, so it is positive exactly when
`c` lies strictly on the side of the plane through the origin spanned by `a, b` into which the
normal `a × b` points, zero on that plane, negative on the other side. -/
theorem orient3d_origin_eq_inner (a b c : Point3D) :
    orient3d 0 a b c = inner ℝ (cross3 a b) c := by
  simpa using orient3d_eq_inner_cross3 0 a b c

theorem orient3d_origin_pos_iff (a b c : Point3D) :
    0 < orient3d 0 a b c ↔ 0 < inner ℝ (cross3 a b) c := by
  rw [orient3d_origin_eq_inner]

/-! ## Affine independence and coplanarity -/

/-- `orient3d a b c d ≠ 0` exactly when the four points are affinely independent. -/
theorem orient3d_ne_zero_iff_affineIndependent (a b c d : Point3D) :
    orient3d a b c d ≠ 0 ↔ AffineIndependent ℝ ![a, b, c, d] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4)),
    ← LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
      (LinearEquiv.ker _)]
  have hrow : (⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘
      (fun i : {x : Fin 4 // x ≠ 0} => ![a, b, c, d] i -ᵥ ![a, b, c, d] 0) ∘
      ⇑(finSuccAboveEquiv (0 : Fin 4))) =
      Matrix.row (Matrix.of ![(b - a).toVec, (c - a).toVec, (d - a).toVec]) := by
    funext i
    fin_cases i <;> rfl
  rw [hrow, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, orient3d_eq_det]
  rfl

/-- Four points are coplanar exactly when they are not affinely independent. -/
theorem coplanar_iff_not_affineIndependent (a b c d : Point3D) :
    Coplanar ℝ ({a, b, c, d} : Set Point3D) ↔ ¬ AffineIndependent ℝ ![a, b, c, d] := by
  have hs : ({a, b, c, d} : Set Point3D) = Set.range ![a, b, c, d] := by
    simp_rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [hs, coplanar_iff_finrank_le_two,
    finrank_vectorSpan_le_iff_not_affineIndependent ℝ _ (n := 2) (by simp)]

/-- **Key theorem.** `orient3d a b c d = 0` exactly when the four points are coplanar. -/
theorem orient3d_eq_zero_iff_coplanar (a b c d : Point3D) :
    orient3d a b c d = 0 ↔ Coplanar ℝ ({a, b, c, d} : Set Point3D) := by
  rw [coplanar_iff_not_affineIndependent, ← orient3d_ne_zero_iff_affineIndependent, not_not]

end ComputationalGeometry
