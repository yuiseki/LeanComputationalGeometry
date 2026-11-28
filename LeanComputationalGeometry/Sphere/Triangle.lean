import LeanComputationalGeometry.Sphere.Hull
import LeanComputationalGeometry.Triangle

/-!
# Spherical triangles and point in spherical triangle

A **spherical triangle** with vertices `a, b, c` on the unit sphere is the set of points of the
sphere on the left of, or on, each of the three great circles through consecutive vertices:

`sphTriangle a b c = {p ∈ S² | 0 ≤ orientS a b p ∧ 0 ≤ orientS b c p ∧ 0 ≤ orientS c a p}`,

where `orientS a b p = det(a, b, p)` says on which side of the plane through `0, a, b` the point
`p` lies. This is the spherical analogue of `Triangle.ContainsTest`.

Proved here, for vertices in the open upper hemisphere:

* **barycentric coordinates in space** (`orientS_smul_sum`): `det(b,c,p) a + det(c,a,p) b +
  det(a,b,p) c = det(a,b,c) p`;
* **a counterclockwise spherical triangle stays in the open hemisphere**
  (`sphTriangle_subset_upperHemi`): when `0 < orientS a b c`, every point of the triangle has
  `z > 0`, so the hypothesis "inside the hemisphere" is automatic for its points;
* **point in spherical triangle is point in planar triangle** after the gnomonic projection
  (`mem_sphTriangle_iff_containsTest`, `mem_sphTriangle_iff_mem_toSet`), with the orientation of
  the triangle kept (`isCCW_gnomonicTri_iff`);
* **the image is the planar triangle** (`gnomonic_image_sphTriangle`) and **the spherical triangle
  is the spherical hull of its vertices** (`sphTriangle_eq_sphHull`).

Counterexample (`not_sphTriangle_subset_upperHemi_of_cw`): for a clockwise vertex order the three
half-space conditions describe the *complement* side, which reaches the lower hemisphere: the
south pole lies in `sphTriangle a c b` for the counterclockwise triangle `a, b, c` around the
north pole.
-/

namespace ComputationalGeometry

open Set

/-- The spherical triangle with vertices `a, b, c`: the points of the sphere on the left of, or
on, each edge's great circle. -/
def sphTriangle (a b c : Point3D) : Set Point3D :=
  {p | p ∈ S2 ∧ 0 ≤ orientS a b p ∧ 0 ≤ orientS b c p ∧ 0 ≤ orientS c a p}

/-- The planar triangle of the gnomonic images. -/
noncomputable def gnomonicTri (a b c : Point3D) : Triangle := ⟨gnomonic a, gnomonic b, gnomonic c⟩

/-- **Barycentric coordinates in space.** -/
theorem orientS_smul_sum (a b c p : Point3D) :
    orientS b c p • a + orientS c a p • b + orientS a b p • c = orientS a b c • p := by
  apply Point3D.ext <;>
  · simp only [orientS_def, Point3D.x_add, Point3D.y_add, Point3D.z_add, Point3D.x_smul,
      Point3D.y_smul, Point3D.z_smul]
    ring

theorem ne_zero_of_mem_S2 {p : Point3D} (hp : p ∈ S2) : p ≠ 0 := by
  rintro rfl
  have : ‖(0 : Point3D)‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  simp at this

/-- **A counterclockwise spherical triangle with vertices in the open upper hemisphere lies in
it.** -/
theorem sphTriangle_subset_upperHemi {a b c : Point3D} (ha : 0 < a.z) (hb : 0 < b.z)
    (hc : 0 < c.z) (habc : 0 < orientS a b c) : sphTriangle a b c ⊆ upperHemi := by
  rintro p ⟨hp, h₁, h₂, h₃⟩
  refine ⟨hp, ?_⟩
  have hz := congrArg Point3D.z (orientS_smul_sum a b c p)
  simp only [Point3D.z_add, Point3D.z_smul] at hz
  -- `det(a,b,c) p.z` is a nonnegative combination of positive heights
  have hnn : 0 ≤ orientS a b c * p.z := by rw [← hz]; positivity
  rcases (nonneg_of_mul_nonneg_right (by linarith) habc).lt_or_eq with h | h
  · exact h
  · -- if `p.z = 0` all three weights vanish, so `det(a,b,c) p = 0` and `p = 0`
    exfalso
    have hz0 : orientS b c p * a.z + orientS c a p * b.z + orientS a b p * c.z = 0 := by
      rw [hz, ← h, mul_zero]
    have k₁ := mul_nonneg h₂ ha.le
    have k₂ := mul_nonneg h₃ hb.le
    have k₃ := mul_nonneg h₁ hc.le
    have e₁ : orientS b c p = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left (by linarith) ha) h₂
    have e₂ : orientS c a p = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hb) h₃
    have e₃ : orientS a b p = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hc) h₁
    have hsum := orientS_smul_sum a b c p
    rw [e₁, e₂, e₃] at hsum
    simp only [zero_smul, add_zero] at hsum
    exact ne_zero_of_mem_S2 hp ((smul_eq_zero.mp hsum.symm).resolve_left habc.ne')

theorem orientS_nonneg_iff {a b p : Point3D} (ha : 0 < a.z) (hb : 0 < b.z) (hp : 0 < p.z) :
    0 ≤ orient (gnomonic a) (gnomonic b) (gnomonic p) ↔ 0 ≤ orientS a b p := by
  rw [orient_gnomonic ha.ne' hb.ne' hp.ne']
  exact div_nonneg_iff_of_pos_right' (by positivity)
where
  div_nonneg_iff_of_pos_right' {x y : ℝ} (hy : 0 < y) : 0 ≤ x / y ↔ 0 ≤ x :=
    ⟨fun h => by simpa [hy.ne'] using mul_nonneg h hy.le, fun h => div_nonneg h hy.le⟩

/-- The gnomonic triangle turns counterclockwise exactly when the spherical one does. -/
theorem isCCW_gnomonicTri_iff {a b c : Point3D} (ha : 0 < a.z) (hb : 0 < b.z) (hc : 0 < c.z) :
    (gnomonicTri a b c).IsCCW ↔ 0 < orientS a b c :=
  orient_gnomonic_pos_iff ha hb hc

/-- **Point in spherical triangle = the planar edge test on the gnomonic images**, for points of
the open upper hemisphere. -/
theorem mem_sphTriangle_iff_containsTest {a b c p : Point3D} (ha : 0 < a.z) (hb : 0 < b.z)
    (hc : 0 < c.z) (hp : p ∈ upperHemi) :
    p ∈ sphTriangle a b c ↔ (gnomonicTri a b c).ContainsTest (gnomonic p) := by
  simp only [sphTriangle, Triangle.ContainsTest, gnomonicTri, mem_ofPred_eq,
    orientS_nonneg_iff ha hb hp.2, orientS_nonneg_iff hb hc hp.2, orientS_nonneg_iff hc ha hp.2,
    hp.1, true_and]

/-- **Point in spherical triangle = point in planar triangle.** -/
theorem mem_sphTriangle_iff_mem_toSet {a b c p : Point3D} (ha : 0 < a.z) (hb : 0 < b.z)
    (hc : 0 < c.z) (habc : 0 < orientS a b c) (hp : p ∈ upperHemi) :
    p ∈ sphTriangle a b c ↔ gnomonic p ∈ (gnomonicTri a b c).toSet := by
  rw [mem_sphTriangle_iff_containsTest ha hb hc hp,
    Triangle.mem_toSet_iff_containsTest ((isCCW_gnomonicTri_iff ha hb hc).mpr habc)]

/-- **The gnomonic image of a spherical triangle is the planar triangle.** -/
theorem gnomonic_image_sphTriangle {a b c : Point3D} (ha : 0 < a.z) (hb : 0 < b.z)
    (hc : 0 < c.z) (habc : 0 < orientS a b c) :
    gnomonic '' sphTriangle a b c = (gnomonicTri a b c).toSet := by
  ext u
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_sphTriangle_iff_mem_toSet ha hb hc habc
      (sphTriangle_subset_upperHemi ha hb hc habc hp)).mp hp
  · intro hu
    refine ⟨gnomonicInv u, ?_, gnomonic_gnomonicInv u⟩
    rw [mem_sphTriangle_iff_mem_toSet ha hb hc habc (gnomonicInv_mem u), gnomonic_gnomonicInv]
    exact hu

/-- **The spherical triangle is the spherical hull of its vertices.** -/
theorem sphTriangle_eq_sphHull {a b c : Point3D} (ha : a ∈ upperHemi) (hb : b ∈ upperHemi)
    (hc : c ∈ upperHemi) (habc : 0 < orientS a b c) :
    sphTriangle a b c = sphHull {a, b, c} := by
  have hA : ({a, b, c} : Set Point3D) ⊆ {p | 0 < p.z} := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq]
    exact ⟨ha.2, hb.2, hc.2⟩
  have hH : sphHull {a, b, c} ⊆ upperHemi := by
    rintro p hp
    obtain ⟨hpS, v, hv, hvz, rfl⟩ := hp
    refine ⟨hpS, ?_⟩
    simp only [radial, Point3D.z_smul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr fun h => by simp [h] at hvz)) hvz
  have hT := sphTriangle_subset_upperHemi ha.2 hb.2 hc.2 habc
  have himg : gnomonic '' sphTriangle a b c = gnomonic '' sphHull {a, b, c} := by
    rw [gnomonic_image_sphTriangle ha.2 hb.2 hc.2 habc, gnomonic_image_sphHull hA, Triangle.toSet,
      gnomonicTri, image_insert_eq, image_insert_eq, image_singleton]
  exact (gnomonic_injOn.image_eq_image_iff hT hH).mp himg

/-- North pole and three points around it, at height `1/2` (unnormalised directions suffice for
the orientation signs). -/
theorem not_sphTriangle_subset_upperHemi_of_cw :
    (Point3D.mk 0 0 (-1)) ∈ sphTriangle (Point3D.mk 1 0 1) (Point3D.mk (-1) (-1) 1)
      (Point3D.mk (-1) 1 1) ∧
    0 < orientS (Point3D.mk 1 0 1) (Point3D.mk (-1) 1 1) (Point3D.mk (-1) (-1) 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    have h : ‖Point3D.mk 0 0 (-1)‖ ^ 2 = 1 := by
      rw [norm_sq_eq]; simp [Point3D.x_mk, Point3D.y_mk, Point3D.z_mk]
    nlinarith [norm_nonneg (Point3D.mk 0 0 (-1))]
  all_goals simp only [orientS_def, Point3D.x_mk, Point3D.y_mk, Point3D.z_mk]; norm_num

end ComputationalGeometry
