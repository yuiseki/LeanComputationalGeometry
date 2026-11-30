import LeanComputationalGeometry.Space3D.Basic
import LeanComputationalGeometry.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The sphere S², and its connections to ℝ³ and ℝ²

The sphere is Mathlib's `Metric.sphere (0 : Point3D) 1` inside `ℝ³ = EuclideanSpace ℝ (Fin 3)`;
nothing new is defined for its points. Spherical predicates are three-dimensional ones with the
origin as first point.

* **Spherical orientation**: `orientS a b c = orient3d 0 a b c`, the side of the great circle
  through `a, b` on which `c` lies (`orient3d_origin_eq_inner`). Degenerate case: for antipodal
  `a, -a` it vanishes for every `c` (`orientS_antipodal`): no great circle is singled out.
* **Great-circle arcs**: `arc a b`, the unit vectors in the cone spanned by `a, b`. For antipodal
  points it is the two points only (`arc_antipodal`): the arc between antipodes is undefined.
* **Gnomonic projection** from the upper hemisphere `upperHemi` (`0 < z`) to the plane
  (`gnomonic p = (x / z, y / z)`): a bijection `upperHemi ≃ ℝ²` (`gnomonic_gnomonicInv`,
  `gnomonicInv_gnomonic`, `gnomonic_injOn`); it multiplies orientations by the positive factor
  `1 / (z_a z_b z_c)` (`orient_gnomonic`), so spherical orientation is planar orientation of the
  images (`orient_gnomonic_pos_iff`); and it maps arcs onto segments (`gnomonic_image_arc`).
  Hence **arc intersection in a hemisphere reduces to segment intersection in the plane**
  (`arc_inter_nonempty_iff`, `gnomonic_image_arc_inter`).
* **Maps between the three spaces**: the plane embedding `embed` and the projection `proj`
  (`proj_embed`, `orient3d_embed`: planar orientation is a 3-D orientation), the radial
  projection `radial` onto the sphere, which keeps the sign of spherical orientation
  (`orientS_radial`), and Mathlib's stereographic projection `stereographic'` from the sphere minus
  a point (`stereoS2_source`).
* **No global flattening**: there is no continuous surjection from the sphere onto the plane
  (`not_exists_continuous_surjective`), so in particular no homeomorphism; reductions to the plane
  are made one hemisphere at a time.
-/

namespace ComputationalGeometry

open Set Point3D

/-- The unit sphere of `ℝ³` (Mathlib's `Metric.sphere`). -/
abbrev S2 : Set Point3D := Metric.sphere (0 : Point3D) 1

theorem norm_sq_eq (p : Point3D) : ‖p‖ ^ 2 = p.x ^ 2 + p.y ^ 2 + p.z ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Point3D.x, Point3D.y, Point3D.z, sq_abs]

theorem mem_S2_iff (p : Point3D) : p ∈ S2 ↔ p.x ^ 2 + p.y ^ 2 + p.z ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_eq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have := norm_nonneg p
    nlinarith [sq_nonneg (‖p‖ - 1), sq_nonneg (‖p‖ + 1)]

/-! ## Spherical orientation -/

/-- The spherical orientation of `a, b, c`: on which side of the great circle `a b` is `c`. -/
noncomputable def orientS (a b c : Point3D) : ℝ := orient3d 0 a b c

theorem orientS_def (a b c : Point3D) : orientS a b c =
    a.x * (b.y * c.z - b.z * c.y) + a.y * (b.z * c.x - b.x * c.z) + a.z * (b.x * c.y - b.y * c.x) := by
  simp only [orientS, orient3d_def, x_zero, y_zero, z_zero, sub_zero]

/-- **Antipodal points determine no great circle.** -/
theorem orientS_antipodal (a c : Point3D) : orientS a (-a) c = 0 := by
  rw [orientS_def]; simp only [x_neg, y_neg, z_neg]; ring

theorem orientS_smul_left (r : ℝ) (a b c : Point3D) : orientS (r • a) b c = r * orientS a b c := by
  simp only [orientS_def, x_smul, y_smul, z_smul]; ring

theorem orientS_smul_mid (r : ℝ) (a b c : Point3D) : orientS a (r • b) c = r * orientS a b c := by
  simp only [orientS_def, x_smul, y_smul, z_smul]; ring

theorem orientS_smul_right (r : ℝ) (a b c : Point3D) : orientS a b (r • c) = r * orientS a b c := by
  simp only [orientS_def, x_smul, y_smul, z_smul]; ring

/-! ## Great-circle arcs -/

/-- The great-circle arc from `a` to `b`: unit vectors that are nonnegative combinations of them.
For non-antipodal unit vectors this is the minor arc. -/
def arc (a b : Point3D) : Set Point3D :=
  {p | p ∈ S2 ∧ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ p = s • a + t • b}

/-- **The arc between antipodes is just the two points.** -/
theorem arc_antipodal {a : Point3D} (ha : a ∈ S2) : arc a (-a) = {a, -a} := by
  ext p
  simp only [arc, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, s, t, -, -, rfl⟩
    have e : s • a + t • -a = (s - t) • a := by rw [smul_neg, sub_smul, sub_eq_add_neg]
    rw [e] at hp ⊢
    rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp ha, mul_one,
      Real.norm_eq_abs] at hp
    rcases abs_eq (zero_le_one' ℝ) |>.mp hp with h | h
    · left; rw [h, one_smul]
    · right; rw [h, neg_one_smul]
  · rintro (rfl | rfl)
    · exact ⟨ha, 1, 0, zero_le_one, le_rfl, by simp⟩
    · refine ⟨?_, 0, 1, le_rfl, zero_le_one, by simp⟩
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp ha

/-! ## The gnomonic projection -/

/-- The open upper hemisphere. -/
def upperHemi : Set Point3D := {p | p ∈ S2 ∧ 0 < p.z}

/-- Central projection from the origin onto the plane `z = 1`, read in the plane. -/
noncomputable def gnomonic (p : Point3D) : Point2D := Point2D.mk (p.x / p.z) (p.y / p.z)

/-- The point of the plane `z = 1` above `u`. -/
noncomputable def liftZ1 (u : Point2D) : Point3D := Point3D.mk u.x u.y 1

/-- Back to the sphere: normalise the lifted point. -/
noncomputable def gnomonicInv (u : Point2D) : Point3D := ‖liftZ1 u‖⁻¹ • liftZ1 u

theorem liftZ1_ne_zero (u : Point2D) : liftZ1 u ≠ 0 := by
  intro h; have := congrArg Point3D.z h; simp [liftZ1] at this

theorem gnomonic_smul {r : ℝ} (hr : r ≠ 0) (p : Point3D) : gnomonic (r • p) = gnomonic p := by
  apply Point2D.ext <;> simp only [gnomonic, Point2D.x_mk, Point2D.y_mk, x_smul, y_smul, z_smul] <;>
    rw [mul_div_mul_left _ _ hr]

theorem gnomonic_liftZ1 (u : Point2D) : gnomonic (liftZ1 u) = u := by
  apply Point2D.ext <;> simp [gnomonic, liftZ1]

theorem gnomonicInv_mem (u : Point2D) : gnomonicInv u ∈ upperHemi := by
  have hn : 0 < ‖liftZ1 u‖ := norm_pos_iff.mpr (liftZ1_ne_zero u)
  refine ⟨?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, gnomonicInv, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne']
  · simp only [gnomonicInv, z_smul, liftZ1, z_mk, mul_one]; exact inv_pos.mpr hn

theorem gnomonic_gnomonicInv (u : Point2D) : gnomonic (gnomonicInv u) = u := by
  have hn : 0 < ‖liftZ1 u‖ := norm_pos_iff.mpr (liftZ1_ne_zero u)
  rw [gnomonicInv, gnomonic_smul (inv_ne_zero hn.ne'), gnomonic_liftZ1]

theorem gnomonicInv_gnomonic {p : Point3D} (hp : p ∈ upperHemi) : gnomonicInv (gnomonic p) = p := by
  obtain ⟨hs, hz⟩ := hp
  have hl : liftZ1 (gnomonic p) = p.z⁻¹ • p := by
    apply Point3D.ext <;> simp [liftZ1, gnomonic, div_eq_inv_mul, inv_mul_cancel₀ hz.ne']
  rw [gnomonicInv, hl, norm_smul, mem_sphere_zero_iff_norm.mp hs, mul_one, norm_inv,
    Real.norm_eq_abs, abs_of_pos hz, inv_inv, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]

/-- The gnomonic projection is injective on the upper hemisphere. -/
theorem gnomonic_injOn : InjOn gnomonic upperHemi := fun p hp q hq h => by
  rw [← gnomonicInv_gnomonic hp, ← gnomonicInv_gnomonic hq, h]

/-- The gnomonic projection maps the upper hemisphere onto the plane. -/
theorem gnomonic_image_upperHemi : gnomonic '' upperHemi = univ :=
  eq_univ_of_forall fun u => ⟨_, gnomonicInv_mem u, gnomonic_gnomonicInv u⟩

/-- **Orientation under the gnomonic projection.** -/
theorem orient_gnomonic {a b c : Point3D} (ha : a.z ≠ 0) (hb : b.z ≠ 0) (hc : c.z ≠ 0) :
    orient (gnomonic a) (gnomonic b) (gnomonic c) = orientS a b c / (a.z * b.z * c.z) := by
  rw [orient_def, orientS_def]
  simp only [gnomonic, Point2D.x_mk, Point2D.y_mk]
  field_simp
  ring

/-- **Spherical orientation is planar orientation** of the gnomonic images, in the upper
hemisphere. -/
theorem orient_gnomonic_pos_iff {a b c : Point3D} (ha : 0 < a.z) (hb : 0 < b.z) (hc : 0 < c.z) :
    0 < orient (gnomonic a) (gnomonic b) (gnomonic c) ↔ 0 < orientS a b c := by
  rw [orient_gnomonic ha.ne' hb.ne' hc.ne']
  exact div_pos_iff_of_pos_right (by positivity)

/-- **Arcs map onto segments.** -/
theorem gnomonic_image_arc {a b : Point3D} (ha : a ∈ upperHemi) (hb : b ∈ upperHemi) :
    gnomonic '' arc a b = segment ℝ (gnomonic a) (gnomonic b) := by
  have haz := ha.2
  have hbz := hb.2
  ext u
  constructor
  · rintro ⟨p, ⟨hp, s, t, hs, ht, rfl⟩, rfl⟩
    have hD : 0 < s * a.z + t * b.z := by
      rcases hs.lt_or_eq with hs' | hs'
      · positivity
      · rcases ht.lt_or_eq with ht' | ht'
        · subst hs'; simpa using mul_pos ht' hbz
        · subst hs' ht'; simp at hp
    refine ⟨s * a.z / (s * a.z + t * b.z), t * b.z / (s * a.z + t * b.z),
      by positivity, by positivity, by field_simp, ?_⟩
    apply Point2D.ext <;>
      simp only [gnomonic, Point2D.x_add, Point2D.y_add, Point2D.x_smul, Point2D.y_smul,
        Point2D.x_mk, Point2D.y_mk, x_add, y_add, z_add, x_smul, y_smul, z_smul] <;>
      field_simp
  · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
    set v : Point3D := (α / a.z) • a + (β / b.z) • b with hv
    have hvz : v.z = 1 := by
      simp only [hv, z_add, z_smul]; field_simp; linarith
    have hv0 : v ≠ 0 := fun h => by rw [h] at hvz; simp at hvz
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨‖v‖⁻¹ • v, ⟨?_, ‖v‖⁻¹ * (α / a.z), ‖v‖⁻¹ * (β / b.z), by positivity, by positivity,
      ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [hv, smul_add, smul_smul, smul_smul]
    · rw [gnomonic_smul (inv_ne_zero hn.ne')]
      apply Point2D.ext <;>
        simp only [gnomonic, hvz, div_one, Point2D.x_add, Point2D.y_add, Point2D.x_smul,
          Point2D.y_smul, Point2D.x_mk, Point2D.y_mk] <;>
        simp only [hv, x_add, y_add, x_smul, y_smul] <;> field_simp

theorem arc_subset_upperHemi {a b : Point3D} (ha : a ∈ upperHemi) (hb : b ∈ upperHemi) :
    arc a b ⊆ upperHemi := by
  rintro p ⟨hp, s, t, hs, ht, rfl⟩
  refine ⟨hp, ?_⟩
  simp only [z_add, z_smul]
  rcases hs.lt_or_eq with hs' | hs'
  · nlinarith [ha.2, hb.2, mul_pos hs' ha.2, mul_nonneg ht hb.2.le]
  · rcases ht.lt_or_eq with ht' | ht'
    · subst hs'; simpa using mul_pos ht' hb.2
    · subst hs' ht'; simp at hp

/-- The gnomonic image of an intersection of arcs is the intersection of the segments. -/
theorem gnomonic_image_arc_inter {a b c d : Point3D} (ha : a ∈ upperHemi) (hb : b ∈ upperHemi)
    (hc : c ∈ upperHemi) (hd : d ∈ upperHemi) :
    gnomonic '' (arc a b ∩ arc c d) =
      segment ℝ (gnomonic a) (gnomonic b) ∩ segment ℝ (gnomonic c) (gnomonic d) := by
  rw [← gnomonic_image_arc ha hb, ← gnomonic_image_arc hc hd]
  exact (gnomonic_injOn.mono (union_subset (arc_subset_upperHemi ha hb)
    (arc_subset_upperHemi hc hd))).image_inter subset_union_left subset_union_right

/-- **Arc intersection reduces to segment intersection** inside a hemisphere. -/
theorem arc_inter_nonempty_iff {a b c d : Point3D} (ha : a ∈ upperHemi) (hb : b ∈ upperHemi)
    (hc : c ∈ upperHemi) (hd : d ∈ upperHemi) :
    (arc a b ∩ arc c d).Nonempty ↔
      (segment ℝ (gnomonic a) (gnomonic b) ∩ segment ℝ (gnomonic c) (gnomonic d)).Nonempty := by
  rw [← gnomonic_image_arc_inter ha hb hc hd, image_nonempty]

/-! ## Maps between the plane, space and the sphere -/

/-- The plane as the plane `z = 0` of space. -/
noncomputable def embed (p : Point2D) : Point3D := Point3D.mk p.x p.y 0

/-- Orthogonal projection of space onto the plane `z = 0`. -/
noncomputable def proj (q : Point3D) : Point2D := Point2D.mk q.x q.y

theorem proj_embed (p : Point2D) : proj (embed p) = p := by
  apply Point2D.ext <;> simp [proj, embed]

/-- The unit vector of the `z` axis. -/
noncomputable def ez : Point3D := Point3D.mk 0 0 1

/-- **Planar orientation is a spatial orientation**: of the embedded points and a point above
the first one. -/
theorem orient3d_embed (a b c : Point2D) :
    orient3d (embed a) (embed b) (embed c) (embed a + ez) = orient a b c := by
  rw [orient3d_def, orient_def]
  simp [embed, ez]
  ring

/-- Embedded points are coplanar. -/
theorem orient3d_embed_eq_zero (a b c d : Point2D) :
    orient3d (embed a) (embed b) (embed c) (embed d) = 0 := by
  rw [orient3d_def]; simp [embed]

/-- Radial projection of space minus the origin onto the sphere. -/
noncomputable def radial (v : Point3D) : Point3D := ‖v‖⁻¹ • v

theorem radial_mem {v : Point3D} (hv : v ≠ 0) : radial v ∈ S2 := by
  rw [mem_sphere_zero_iff_norm, radial, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- **Radial projection keeps spherical orientation** up to a positive factor. -/
theorem orientS_radial (a b c : Point3D) :
    orientS (radial a) (radial b) (radial c) = (‖a‖ * ‖b‖ * ‖c‖)⁻¹ * orientS a b c := by
  simp only [radial, orientS_smul_left, orientS_smul_mid, orientS_smul_right]
  rw [mul_inv, mul_inv]; ring

/-- Stereographic projection of the sphere from the north pole, Mathlib's `stereographic'`. -/
noncomputable def stereoS2 (v : Metric.sphere (0 : Point3D) 1) :
    OpenPartialHomeomorph (Metric.sphere (0 : Point3D) 1) (EuclideanSpace ℝ (Fin 2)) :=
  haveI : Fact (Module.finrank ℝ Point3D = 2 + 1) := ⟨by simp⟩
  stereographic' 2 v

/-- It is defined on the sphere minus the projection point, and onto the whole plane. -/
theorem stereoS2_source (v : Metric.sphere (0 : Point3D) 1) : (stereoS2 v).source = {v}ᶜ := by
  simp [stereoS2]

theorem stereoS2_target (v : Metric.sphere (0 : Point3D) 1) : (stereoS2 v).target = univ := by
  simp [stereoS2]

/-- **No global flattening.** No continuous map from the sphere onto the plane: the sphere is
compact and the plane is not. -/
theorem not_exists_continuous_surjective :
    ¬ ∃ f : Metric.sphere (0 : Point3D) 1 → Point2D, Continuous f ∧ Function.Surjective f := by
  rintro ⟨f, hf, hs⟩
  have hc : IsCompact (range f) := isCompact_range hf
  rw [hs.range_eq] at hc
  exact noncompact_univ Point2D hc

end ComputationalGeometry
