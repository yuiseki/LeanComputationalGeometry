import LeanComputationalGeometry.Space3D.Basic
import Mathlib.Algebra.Quaternion

/-!
# Rigid motions and two-view camera geometry

Vectors are `Fin 3 → ℝ` (Mathlib's cross product `⨯₃` and dot product `⬝ᵥ`;
`Point3D.toVec` maps the library's points to them). Rotations are Mathlib's
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`.

## Rigid motions

* `rigid R t x = R x + t`; composition and inverse (`rigid_comp`,
  `rigid_inv_left`), distances preserved by orthogonal `R` (`dist_rigid`),
  `orient3d` multiplied by `det R` (`orient3d_linear`): proper rotations keep
  orientation, reflections reverse it.
* **Affine is not rigid**: a scaling keeps orientation but not distances, a
  shear keeps volume and orientation but not distances
  (`scale_not_isometry`, `shear_det_one_not_isometry`).
* **Euler angles degenerate** (gimbal lock): `R_z(α) R_y(0) R_z(γ)` depends only
  on `α + γ` (`euler_gimbal_lock`).
* **Quaternions**: `q` and `−q` define the same rotation `v ↦ q v q⁻¹`
  (`quaternion_double_cover`); for `q ≠ 0` the map preserves the norm and the
  real part (`quaternion_conj_normSq`, `quaternion_conj_re`), so it is an
  isometry of the pure quaternions `ℝ³`; that every rotation arises is not
  proved.

## Two views (normalized cameras)

A camera with pose `(R, t)` sees the world point `X` at camera coordinates
`R X + t` and, in front of it (*cheirality*: positive depth), at the image point
`(R X + t) / depth`. For two cameras the relative pose is `X₂ = R X₁ + t`.

* **Epipolar constraint**: `x₂ ⬝ (t ⨯ R x₁) = 0` for the image points of any
  world point (`epipolar`), i.e. `x₂ᵀ E x₁ = 0` with `E = [t]ₓ R`.
* **Planar scenes**: points of the plane `nᵀX = d` (`d ≠ 0`) map by the
  homography `R + t nᵀ/d` (`homography`).
* **Triangulation**: if `R x₁` and `x₂` are not parallel, the depths and hence
  the point are unique (`triangulation_unique`).
* **Pure rotation** (`t = 0`): every point on a ray from the centre gives the
  same pair of images, so depth cannot be recovered (`pure_rotation_depth`).
* **Scale and similarity gauge**: scaling the world and the translations by
  `s > 0`, or applying any similarity `X ↦ s Q X + u` to the world with the
  compensating change of camera poses, leaves all images unchanged
  (`image_scale`, `image_similarity`): images determine a reconstruction at
  most up to a similarity.
-/

namespace ComputationalGeometry.Camera

open Matrix

/-- Vectors of `ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- The rigid motion `x ↦ R x + t`. -/
def rigid (R : Matrix (Fin 3) (Fin 3) ℝ) (t x : Vec3) : Vec3 := R *ᵥ x + t

theorem rigid_comp (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ x : Vec3) :
    rigid R₁ t₁ (rigid R₂ t₂ x) = rigid (R₁ * R₂) (R₁ *ᵥ t₂ + t₁) x := by
  simp only [rigid, mulVec_add, mulVec_mulVec]; abel

/-- The inverse of a rigid motion with orthogonal `R`. -/
theorem rigid_inv_left {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (t x : Vec3) : rigid Rᵀ (-(Rᵀ *ᵥ t)) (rigid R t x) = x := by
  have h : Rᵀ * R = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  simp only [rigid, mulVec_add, mulVec_mulVec, h, one_mulVec]; abel

/-- Orthogonal matrices preserve dot products. -/
theorem dot_orthogonal {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (u v : Vec3) : (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  have h : Rᵀ * R = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  calc (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = ((R *ᵥ u) ᵥ* R) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = (Rᵀ *ᵥ (R *ᵥ u)) ⬝ᵥ v := by rw [mulVec_transpose]
    _ = u ⬝ᵥ v := by rw [mulVec_mulVec, h, one_mulVec]

/-- **Rigid motions preserve squared distances.** -/
theorem dist_rigid {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (t x y : Vec3) :
    (rigid R t x - rigid R t y) ⬝ᵥ (rigid R t x - rigid R t y) = (x - y) ⬝ᵥ (x - y) := by
  have : rigid R t x - rigid R t y = R *ᵥ (x - y) := by simp [rigid, mulVec_sub]
  rw [this, dot_orthogonal hR]

/-- **Orientation under a linear map**: `orient3d` is multiplied by `det R`. -/
theorem orient3d_linear (R : Matrix (Fin 3) (Fin 3) ℝ) (u v w : Vec3) :
    (R *ᵥ u) ⬝ᵥ ((R *ᵥ v) ⨯₃ (R *ᵥ w)) = R.det * (u ⬝ᵥ (v ⨯₃ w)) := by
  rw [triple_product_eq_det, triple_product_eq_det]
  have : (Matrix.of ![R *ᵥ u, R *ᵥ v, R *ᵥ w] : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![u, v, w] * Rᵀ := by
    ext i j
    fin_cases i <;> simp [mul_apply, mulVec, dotProduct, mul_comm]
  change (Matrix.of ![R *ᵥ u, R *ᵥ v, R *ᵥ w]).det = R.det * (Matrix.of ![u, v, w]).det
  rw [this, det_mul, det_transpose, mul_comm]

/-- **A scaling is not an isometry**, though it keeps orientation. -/
theorem scale_not_isometry :
    (!![2, 0, 0; 0, 2, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ).det = 8 ∧
      ((!![2, 0, 0; 0, 2, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) ⬝ᵥ
        ((!![2, 0, 0; 0, 2, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) ≠
        (![1, 0, 0] : Vec3) ⬝ᵥ ![1, 0, 0] := by
  refine ⟨by simp [det_fin_three]; norm_num, ?_⟩
  simp [mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

/-- A shear: determinant one. -/
def shear : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 0; 0, 0, 1]

/-- **A volume- and orientation-preserving affine map need not be rigid.** -/
theorem shear_det_one_not_isometry :
    shear.det = 1 ∧ (shear *ᵥ ![0, 1, 0]) ⬝ᵥ (shear *ᵥ ![0, 1, 0]) ≠ (![0, 1, 0] : Vec3) ⬝ᵥ ![0, 1, 0] := by
  refine ⟨by simp [shear, det_fin_three], ?_⟩
  simp [shear, mulVec, dotProduct, Fin.sum_univ_three]

/-- Rotation about the `z` axis. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- Rotation about the `y` axis. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ]

theorem rotZ_mul (α γ : ℝ) : rotZ α * rotZ γ = rotZ (α + γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- **Gimbal lock**: with middle angle `0`, the `z–y–z` Euler angles `(α, 0, γ)`
and `(α + δ, 0, γ − δ)` give the same rotation. -/
theorem euler_gimbal_lock (α γ δ : ℝ) :
    rotZ α * rotY 0 * rotZ γ = rotZ (α + δ) * rotY 0 * rotZ (γ - δ) := by
  have h : rotY 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotY]
  rw [h, mul_one, mul_one, rotZ_mul, rotZ_mul]; ring_nf

/-- **Double cover**: `q` and `−q` give the same map `v ↦ q v q⁻¹`. -/
theorem quaternion_double_cover (q v : Quaternion ℝ) : (-q) * v * (-q)⁻¹ = q * v * q⁻¹ := by
  have : (-q)⁻¹ = -q⁻¹ := by
    change (Quaternion.normSq (-q))⁻¹ • star (-q) = -((Quaternion.normSq q)⁻¹ • star q)
    rw [Quaternion.normSq_neg, star_neg, smul_neg]
  rw [this]; simp

/-- `re (a b) = re (b a)`. -/
theorem quaternion_re_mul_comm (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

/-- **Conjugation preserves the norm**: `|q v q⁻¹|² = |v|²` for `q ≠ 0`. -/
theorem quaternion_conj_normSq {q : Quaternion ℝ} (hq : q ≠ 0) (v : Quaternion ℝ) :
    Quaternion.normSq (q * v * q⁻¹) = Quaternion.normSq v := by
  have h0 : Quaternion.normSq q ≠ 0 := by rwa [Ne, Quaternion.normSq_eq_zero]
  rw [map_mul, map_mul, map_inv₀]
  field_simp

/-- **Conjugation preserves the real part**, so it maps pure quaternions
(vectors of `ℝ³`) to pure quaternions, isometrically. -/
theorem quaternion_conj_re {q : Quaternion ℝ} (hq : q ≠ 0) (v : Quaternion ℝ) :
    (q * v * q⁻¹).re = v.re := by
  rw [quaternion_re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-! ## Two views -/

/-- The image of camera coordinates `Y` (meaningful for positive depth `Y 2`). -/
noncomputable def image (Y : Vec3) : Vec3 := (Y 2)⁻¹ • Y

/-- **The epipolar constraint.** If `X₂ = R X₁ + t` and `xᵢ = Xᵢ / zᵢ`, then
`x₂ ⬝ (t ⨯ R x₁) = 0`. -/
theorem epipolar (R : Matrix (Fin 3) (Fin 3) ℝ) (t X₁ : Vec3) (z₁ z₂ : ℝ) :
    (z₂⁻¹ • (R *ᵥ X₁ + t)) ⬝ᵥ (t ⨯₃ (R *ᵥ (z₁⁻¹ • X₁))) = 0 := by
  rw [mulVec_smul, LinearMap.map_smul, dotProduct_smul, smul_dotProduct]
  have : t ⨯₃ (R *ᵥ X₁) = t ⨯₃ (R *ᵥ X₁ + t) := by
    rw [LinearMap.map_add, cross_self, add_zero]
  rw [this, dot_cross_self]; simp

/-- **Planar homography.** For a point on the plane `n ⬝ X₁ = d`, `d ≠ 0`,
`R X₁ + t = (R + t nᵀ/d) X₁`. -/
theorem homography (R : Matrix (Fin 3) (Fin 3) ℝ) (t n X₁ : Vec3) {d : ℝ} (hd : d ≠ 0)
    (hX : n ⬝ᵥ X₁ = d) : R *ᵥ X₁ + t = (R + d⁻¹ • vecMulVec t n) *ᵥ X₁ := by
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, hX]
  ext i; simp [Pi.smul_apply, smul_eq_mul]; field_simp

/-- Non-parallel vectors: `a u = b v` forces `a = b = 0`. -/
theorem eq_zero_of_smul_eq {u v : Vec3} (h : u ⨯₃ v ≠ 0) {a b : ℝ} (hab : a • u = b • v) :
    a = 0 ∧ b = 0 := by
  have h1 : a • (u ⨯₃ v) = 0 := by
    have e : a • (u ⨯₃ v) = (a • u) ⨯₃ v := by simp
    rw [e, hab]; simp [cross_self]
  have h2 : b • (u ⨯₃ v) = 0 := by
    have e : b • (u ⨯₃ v) = u ⨯₃ (b • v) := by simp
    rw [e, ← hab]; simp [cross_self]
  exact ⟨(smul_eq_zero.mp h1).resolve_right h, (smul_eq_zero.mp h2).resolve_right h⟩

/-- **Triangulation is unique away from degeneracy**: if `R x₁` and `x₂` are
not parallel, the depths `z₁, z₂` with `z₂ x₂ = z₁ R x₁ + t` are unique. -/
theorem triangulation_unique {R : Matrix (Fin 3) (Fin 3) ℝ} {t x₁ x₂ : Vec3}
    (h : (R *ᵥ x₁) ⨯₃ x₂ ≠ 0) {z₁ z₂ w₁ w₂ : ℝ} (hz : z₂ • x₂ = z₁ • (R *ᵥ x₁) + t)
    (hw : w₂ • x₂ = w₁ • (R *ᵥ x₁) + t) : z₁ = w₁ ∧ z₂ = w₂ := by
  have : (z₁ - w₁) • (R *ᵥ x₁) = (z₂ - w₂) • x₂ := by
    rw [sub_smul, sub_smul, hz, hw]; abel
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_eq h this
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- **Pure rotation**: with zero baseline, `X` and `λ X` (`λ ≠ 0`) have the same
image in both cameras; depth along a ray is not observable. -/
theorem pure_rotation_depth (R : Matrix (Fin 3) (Fin 3) ℝ) (X : Vec3) {l : ℝ} (hl : l ≠ 0)
    (hX : X 2 ≠ 0) :
    image (l • X) = image X ∧ image (R *ᵥ (l • X)) = image (R *ᵥ X) := by
  constructor
  · simp only [image, Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1; field_simp
  · rw [mulVec_smul]
    simp only [image, Pi.smul_apply, smul_eq_mul, smul_smul]
    by_cases h : (R *ᵥ X) 2 = 0
    · simp [h]
    · congr 1; field_simp

/-- **Scale ambiguity**: scaling the world points and the camera translation by
`s ≠ 0` leaves the image unchanged. -/
theorem image_scale (R : Matrix (Fin 3) (Fin 3) ℝ) (t X : Vec3) {s : ℝ} (hs : s ≠ 0) :
    image (rigid R (s • t) (s • X)) = image (rigid R t X) := by
  have : rigid R (s • t) (s • X) = s • rigid R t X := by simp [rigid, mulVec_smul, smul_add]
  rw [this]
  simp only [image, Pi.smul_apply, smul_eq_mul, smul_smul]
  by_cases h : rigid R t X 2 = 0
  · simp [h]
  · congr 1; field_simp

/-- **Similarity gauge freedom**: for a world similarity `X ↦ s Q X + u`
(`Q` orthogonal, `s ≠ 0`), the camera `(R Qᵀ, s t − R Qᵀ u)` sees the
transformed point where `(R, t)` saw the original one. -/
theorem image_similarity {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (t u X : Vec3) {s : ℝ} (hs : s ≠ 0) :
    image (rigid (R * Qᵀ) (s • t - (R * Qᵀ) *ᵥ u) (s • (Q *ᵥ X) + u)) = image (rigid R t X) := by
  have h : Qᵀ * Q = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have : rigid (R * Qᵀ) (s • t - (R * Qᵀ) *ᵥ u) (s • (Q *ᵥ X) + u) = rigid R (s • t) (s • X) := by
    simp only [rigid, mulVec_add, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]
    abel
  rw [this, image_scale R t X hs]

end ComputationalGeometry.Camera
