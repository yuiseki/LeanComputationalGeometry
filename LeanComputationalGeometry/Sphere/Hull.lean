import LeanComputationalGeometry.Sphere.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Spherical convex hulls and spherical Voronoi cells

* `gnomonic_image_segment`: central projection maps a segment of the open half-space `z > 0` onto
  the segment between the images (a perspective map).
* `sphHull A`: the spherical convex hull of a set `A` of the open upper half-space, the radial
  projection of its convex hull. **It is the convex hull in the gnomonic plane**:
  `gnomonic '' sphHull A = convexHull ℝ (gnomonic '' A)` (`gnomonic_image_sphHull`). So spherical
  hulls of sets inside a hemisphere are computed by planar hull algorithms after the gnomonic
  projection. Sets not inside an open hemisphere (e.g. containing antipodal points) are not
  covered: their cone contains a line and the radial image is not a proper spherical polygon.
* `sphVoronoiCell S s`: the points of the sphere whose geodesic distance (the angle) to `s` is at
  most that to every site of `S`. **It is the Euclidean (chordal) Voronoi cell of `ℝ³` cut by the
  sphere** (`sphVoronoiCell_eq`), because `‖p - s‖² = 2 - 2 ⟪p, s⟫` on the unit sphere. So
  spherical Voronoi cells are convex polyhedral cones intersected with the sphere.

Not formalised: the spherical Delaunay triangulation (the convex hull of the sites in `ℝ³`, which
needs a 3-D hull), spherical polygons beyond a hemisphere, spherical triangulation.
-/

namespace ComputationalGeometry

open Set Point3D

theorem gnomonic_mem_segment {v₁ v₂ : Point3D} (h₁ : 0 < v₁.z) (h₂ : 0 < v₂.z) {v : Point3D}
    (hv : v ∈ segment ℝ v₁ v₂) : gnomonic v ∈ segment ℝ (gnomonic v₁) (gnomonic v₂) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hv
  have hD : 0 < α * v₁.z + β * v₂.z := by
    rcases hα.lt_or_eq with hα' | hα'
    · positivity
    · subst hα'; have : β = 1 := by linarith
      subst this; simpa using h₂
  refine ⟨α * v₁.z / (α * v₁.z + β * v₂.z), β * v₂.z / (α * v₁.z + β * v₂.z),
    by positivity, by positivity, by field_simp, ?_⟩
  apply Point2D.ext <;>
    simp only [gnomonic, Point2D.x_add, Point2D.y_add, Point2D.x_smul, Point2D.y_smul,
      Point2D.x_mk, Point2D.y_mk, x_add, y_add, z_add, x_smul, y_smul, z_smul] <;>
    field_simp

/-- **Central projection maps segments onto segments** in the half-space `z > 0`. -/
theorem gnomonic_image_segment {v₁ v₂ : Point3D} (h₁ : 0 < v₁.z) (h₂ : 0 < v₂.z) :
    gnomonic '' segment ℝ v₁ v₂ = segment ℝ (gnomonic v₁) (gnomonic v₂) := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact gnomonic_mem_segment h₁ h₂ hv
  · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hN : 0 < α / v₁.z + β / v₂.z := by
      rcases hα.lt_or_eq with hα' | hα'
      · positivity
      · subst hα'; have : β = 1 := by linarith
        subst this; simpa using h₂
    set w : Point3D := (α / v₁.z) • v₁ + (β / v₂.z) • v₂ with hw
    have hwz : w.z = 1 := by
      simp only [hw, z_add, z_smul]; field_simp; linarith
    refine ⟨(α / v₁.z + β / v₂.z)⁻¹ • w, ⟨(α / v₁.z + β / v₂.z)⁻¹ * (α / v₁.z),
      (α / v₁.z + β / v₂.z)⁻¹ * (β / v₂.z), by positivity, by positivity,
      by rw [← mul_add, inv_mul_cancel₀ hN.ne'], by simp only [hw, smul_add, smul_smul]⟩, ?_⟩
    rw [gnomonic_smul (inv_ne_zero hN.ne')]
    apply Point2D.ext <;>
      simp only [gnomonic, hwz, div_one, Point2D.x_add, Point2D.y_add, Point2D.x_smul,
        Point2D.y_smul, Point2D.x_mk, Point2D.y_mk] <;>
      simp only [hw, x_add, y_add, x_smul, y_smul] <;> field_simp

/-- The spherical convex hull of a set in the open upper half-space. -/
def sphHull (A : Set Point3D) : Set Point3D :=
  {p | p ∈ S2 ∧ ∃ v ∈ convexHull ℝ A, 0 < v.z ∧ p = radial v}

theorem z_pos_of_mem_convexHull {A : Set Point3D} (hA : A ⊆ {p | 0 < p.z}) {v : Point3D}
    (hv : v ∈ convexHull ℝ A) : 0 < v.z := by
  have hc : Convex ℝ {p : Point3D | 0 < p.z} := by
    intro x hx y hy α β hα hβ hαβ
    show 0 < (α • x + β • y).z
    simp only [z_add, z_smul]
    have hx : 0 < x.z := hx
    have hy : 0 < y.z := hy
    rcases hα.lt_or_eq with hα' | hα'
    · positivity
    · subst hα'; have : β = 1 := by linarith
      subst this; simpa using hy
  exact convexHull_min hA hc hv

/-- **The spherical hull is the planar hull** after the gnomonic projection. -/
theorem gnomonic_image_sphHull {A : Set Point3D} (hA : A ⊆ {p | 0 < p.z}) :
    gnomonic '' sphHull A = convexHull ℝ (gnomonic '' A) := by
  have key : gnomonic '' sphHull A = gnomonic '' convexHull ℝ A := by
    ext u
    constructor
    · rintro ⟨_, ⟨-, v, hv, hz, rfl⟩, rfl⟩
      have hv0 : v ≠ 0 := fun h => by rw [h] at hz; simp at hz
      exact ⟨v, hv, (gnomonic_smul (inv_ne_zero (norm_ne_zero_iff.mpr hv0)) v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      have hz := z_pos_of_mem_convexHull hA hv
      have hv0 : v ≠ 0 := fun h => by rw [h] at hz; simp at hz
      exact ⟨radial v, ⟨radial_mem hv0, v, hv, hz, rfl⟩,
        gnomonic_smul (inv_ne_zero (norm_ne_zero_iff.mpr hv0)) v⟩
  rw [key]
  apply Subset.antisymm
  · -- the convex set of points of the hull mapping into the planar hull
    have hc : Convex ℝ {v | 0 < v.z ∧ gnomonic v ∈ convexHull ℝ (gnomonic '' A)} := by
      rintro v₁ ⟨h₁, k₁⟩ v₂ ⟨h₂, k₂⟩ α β hα hβ hαβ
      have hmem : α • v₁ + β • v₂ ∈ segment ℝ v₁ v₂ := ⟨α, β, hα, hβ, hαβ, rfl⟩
      refine ⟨?_, (convex_convexHull ℝ _).segment_subset k₁ k₂ (gnomonic_mem_segment h₁ h₂ hmem)⟩
      obtain ⟨α', β', hα', hβ', hαβ', e⟩ := hmem
      rw [← e]; simp only [z_add, z_smul]
      rcases hα'.lt_or_eq with h | h
      · positivity
      · subst h; have : β' = 1 := by linarith
        subst this; simpa using h₂
    rintro _ ⟨v, hv, rfl⟩
    have hsub : A ⊆ {v | 0 < v.z ∧ gnomonic v ∈ convexHull ℝ (gnomonic '' A)} :=
      fun a ha => ⟨hA ha, subset_convexHull ℝ _ (mem_image_of_mem gnomonic ha)⟩
    exact (convexHull_min hsub hc hv).2
  · refine convexHull_min (image_mono (subset_convexHull ℝ A)) ?_
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ α β hα hβ hαβ
    have h₁ := z_pos_of_mem_convexHull hA hv₁
    have h₂ := z_pos_of_mem_convexHull hA hv₂
    have : α • gnomonic v₁ + β • gnomonic v₂ ∈ gnomonic '' segment ℝ v₁ v₂ := by
      rw [gnomonic_image_segment h₁ h₂]; exact ⟨α, β, hα, hβ, hαβ, rfl⟩
    obtain ⟨w, hw, e⟩ := this
    exact ⟨w, (convex_convexHull ℝ A).segment_subset hv₁ hv₂ hw, e⟩

/-! ## Spherical Voronoi cells -/

/-- The spherical Voronoi cell: points of the sphere at most as far (in angle, the geodesic
distance) from `s` as from every site. -/
def sphVoronoiCell (S : Set Point3D) (s : Point3D) : Set Point3D :=
  {p | p ∈ S2 ∧ ∀ t ∈ S, InnerProductGeometry.angle p s ≤ InnerProductGeometry.angle p t}

theorem angle_eq_arccos_inner {p s : Point3D} (hp : p ∈ S2) (hs : s ∈ S2) :
    InnerProductGeometry.angle p s = Real.arccos (inner ℝ p s) := by
  rw [InnerProductGeometry.angle, mem_sphere_zero_iff_norm.mp hp, mem_sphere_zero_iff_norm.mp hs]
  simp

theorem inner_mem_Icc {p s : Point3D} (hp : p ∈ S2) (hs : s ∈ S2) : inner ℝ p s ∈ Icc (-1 : ℝ) 1 := by
  have := abs_real_inner_le_norm p s
  rw [mem_sphere_zero_iff_norm.mp hp, mem_sphere_zero_iff_norm.mp hs, mul_one] at this
  exact abs_le.mp this

theorem dist_sq_eq_on_S2 {p s : Point3D} (hp : p ∈ S2) (hs : s ∈ S2) :
    dist p s ^ 2 = 2 - 2 * inner ℝ p s := by
  rw [dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hp,
    mem_sphere_zero_iff_norm.mp hs]; ring

/-- **Spherical Voronoi cells are chordal Voronoi cells cut by the sphere.** -/
theorem sphVoronoiCell_eq {S : Set Point3D} (hS : S ⊆ S2) {s : Point3D} (hs : s ∈ S2) :
    sphVoronoiCell S s = S2 ∩ {p | ∀ t ∈ S, dist p s ≤ dist p t} := by
  ext p
  simp only [sphVoronoiCell, mem_inter_iff, mem_ofPred_eq]
  refine and_congr_right fun hp => forall₂_congr fun t ht => ?_
  rw [angle_eq_arccos_inner hp hs, angle_eq_arccos_inner hp (hS ht),
    Real.strictAntiOn_arccos.le_iff_ge (inner_mem_Icc hp hs) (inner_mem_Icc hp (hS ht)),
    ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_on_S2 hp hs, dist_sq_eq_on_S2 hp (hS ht)]
  constructor <;> intro h <;> linarith

end ComputationalGeometry
