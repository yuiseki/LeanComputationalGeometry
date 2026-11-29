import LeanComputationalGeometry.Space3D.Camera

/-!
# Pinhole cameras: the physically valid domain of projection

`Camera.image Y = Y / Y₂` is a total function in Lean, because `x / 0 = 0`.
That convention is not a projection: a point at depth zero lies in the plane
of the camera centre and has no image, and a point behind the camera
(negative depth) has a formula value but is not seen. This file separates
the formula from the physically valid projection.

* **Depth zero is not projected**: the formula sends every depth-zero point
  to the zero vector (`image_of_depth_zero`), whatever its direction.
* **The formula cannot see cheirality**: `Y` and `−Y` have the same formula
  value (`image_neg`), although at most one of them is in front of the
  camera. Positive depth must be required separately.
* `project? Y` returns an image only for positive depth
  (`project?_eq_some_iff`, `project?_eq_none_iff`); a returned image lies on
  the plane `z = 1` (`image_two`) and the point is recovered from the image
  and its depth (`depth_smul_image`).
* **Camera pose**: a pose `(R, C)` with `R` orthogonal sends the world point
  `X` to camera coordinates `R (X − C)` (`camCoords`); the world point is
  recovered from the camera coordinates (`world_of_camCoords`), hence from
  the image and the depth (`unproject_project`).
* **Intrinsics and pixels**: focal length `f > 0` and principal point
  `(cx, cy)`; `pixel K Y = (f Y₀/Y₂ + cx, f Y₁/Y₂ + cy)`, and the image point is
  recovered from the pixel (`image_of_pixel`).
* **Frustum**: `InFrustum t Y`: positive depth and `|Y₀|, |Y₁| ≤ t Y₂`, a
  half field of view of `arctan t`. It is a convex cone (`InFrustum.smul`,
  `InFrustum.add`), and its points are exactly the positive-depth points whose
  image lies in the square `[−t, t]²` (`inFrustum_iff`).

Visibility (no occluder between camera and point) is a separate condition,
not implied by positive depth or the frustum.
-/

namespace ComputationalGeometry.Camera

open Matrix

/-- **Depth zero has no image**: the formula sends it to `0`. -/
theorem image_of_depth_zero {Y : Vec3} (h : Y 2 = 0) : image Y = 0 := by
  simp [image, h]

/-- **The formula is blind to cheirality**: `Y` and `−Y` share a formula value. -/
theorem image_neg (Y : Vec3) : image (-Y) = image Y := by
  simp only [image, Pi.neg_apply]
  rw [inv_neg, neg_smul_neg]

/-- A point behind the camera with the same formula image as one in front. -/
example : image ![0, 0, -1] = image ![0, 0, 1] ∧ (![0, 0, -1] : Vec3) 2 < 0 := by
  refine ⟨?_, by simp⟩
  rw [show (![0, 0, -1] : Vec3) = -![0, 0, 1] by ext i; fin_cases i <;> simp, image_neg]

/-- The physically valid projection: defined for positive depth only. -/
noncomputable def project? (Y : Vec3) : Option Vec3 := if 0 < Y 2 then some (image Y) else none

theorem project?_eq_none_iff (Y : Vec3) : project? Y = none ↔ Y 2 ≤ 0 := by
  unfold project?; split_ifs with h <;> simp [h, not_lt.mp]

theorem project?_eq_some_iff (Y x : Vec3) : project? Y = some x ↔ 0 < Y 2 ∧ image Y = x := by
  unfold project?; split_ifs with h <;> simp [h]

/-- An image lies on the plane `z = 1`. -/
theorem image_two {Y : Vec3} (h : Y 2 ≠ 0) : image Y 2 = 1 := by
  simp [image, inv_mul_cancel₀ h]

/-- The point is recovered from its image and depth. -/
theorem depth_smul_image {Y : Vec3} (h : Y 2 ≠ 0) : Y 2 • image Y = Y := by
  simp [image, smul_smul, mul_inv_cancel₀ h]

/-! ## Camera pose -/

/-- Camera coordinates of `X` for a camera at `C` with orientation `R`. -/
def camCoords (R : Matrix (Fin 3) (Fin 3) ℝ) (C X : Vec3) : Vec3 := R *ᵥ (X - C)

theorem transpose_mul_of_orthogonal {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Rᵀ * R = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- **The world point is recovered from camera coordinates.** -/
theorem world_of_camCoords {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (C X : Vec3) : C + Rᵀ *ᵥ camCoords R C X = X := by
  rw [camCoords, mulVec_mulVec, transpose_mul_of_orthogonal hR, one_mulVec]; abel

/-- **Unprojection**: a validly projected point is recovered from its image and
its depth. -/
theorem unproject_project {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {C X x : Vec3} (h : project? (camCoords R C X) = some x) :
    C + Rᵀ *ᵥ ((camCoords R C X) 2 • x) = X := by
  obtain ⟨hd, rfl⟩ := (project?_eq_some_iff _ _).mp h
  rw [depth_smul_image hd.ne', world_of_camCoords hR]

/-! ## Intrinsics -/

/-- Pinhole intrinsics: focal length and principal point. -/
structure Intrinsics where
  f : ℝ
  cx : ℝ
  cy : ℝ
  f_pos : 0 < f

/-- The pixel of camera coordinates `Y` (meaningful for positive depth). -/
noncomputable def pixel (K : Intrinsics) (Y : Vec3) : ℝ × ℝ :=
  (K.f * image Y 0 + K.cx, K.f * image Y 1 + K.cy)

/-- **The image point is recovered from the pixel.** -/
theorem image_of_pixel (K : Intrinsics) {Y : Vec3} (h : Y 2 ≠ 0) :
    image Y = ![((pixel K Y).1 - K.cx) / K.f, ((pixel K Y).2 - K.cy) / K.f, 1] := by
  have hf := K.f_pos.ne'
  ext i; fin_cases i
  · simp [pixel]; field_simp
  · simp [pixel]; field_simp
  · simp [image_two h]

/-! ## Frustum -/

/-- The viewing frustum of half-aperture `arctan t`. -/
def InFrustum (t : ℝ) (Y : Vec3) : Prop := 0 < Y 2 ∧ |Y 0| ≤ t * Y 2 ∧ |Y 1| ≤ t * Y 2

theorem InFrustum.smul {t : ℝ} {Y : Vec3} (h : InFrustum t Y) {s : ℝ} (hs : 0 < s) :
    InFrustum t (s • Y) := by
  obtain ⟨h0, h1, h2⟩ := h
  simp only [InFrustum, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
  refine ⟨mul_pos hs h0, ?_, ?_⟩ <;> nlinarith

theorem InFrustum.add {t : ℝ} {Y Z : Vec3} (hY : InFrustum t Y) (hZ : InFrustum t Z) :
    InFrustum t (Y + Z) := by
  obtain ⟨a0, a1, a2⟩ := hY
  obtain ⟨b0, b1, b2⟩ := hZ
  simp only [InFrustum, Pi.add_apply]
  refine ⟨by linarith, ?_, ?_⟩
  · calc |Y 0 + Z 0| ≤ |Y 0| + |Z 0| := abs_add_le _ _
      _ ≤ t * (Y 2 + Z 2) := by linarith
  · calc |Y 1 + Z 1| ≤ |Y 1| + |Z 1| := abs_add_le _ _
      _ ≤ t * (Y 2 + Z 2) := by linarith

/-- **The frustum is the set of positive-depth points with image in `[−t, t]²`.** -/
theorem inFrustum_iff (t : ℝ) (Y : Vec3) :
    InFrustum t Y ↔ 0 < Y 2 ∧ |image Y 0| ≤ t ∧ |image Y 1| ≤ t := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_, ?_⟩ <;>
    · simp only [image, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h0]
      rw [inv_mul_le_iff₀ h0]; linarith
  · rintro ⟨h0, h1, h2⟩
    simp only [image, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h0] at h1 h2
    rw [inv_mul_le_iff₀ h0] at h1 h2
    exact ⟨h0, by linarith, by linarith⟩

end ComputationalGeometry.Camera
