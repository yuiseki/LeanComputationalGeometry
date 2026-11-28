import LeanComputationalGeometry.Sphere.Basic
import LeanComputationalGeometry.Segment

/-!
# Intersection on the sphere is intersection in the gnomonic plane

For sets `A, B` of the sphere and the gnomonic projection `g`,

`Intersects_{S²}(A, B) ↔ Intersects_{ℝ²}(g(A), g(B))`

holds when **both sets lie in the open upper hemisphere** `upperHemi` (`intersectsS2_iff`). The
reason is that `g` is injective there (`gnomonic_injOn`), so it carries intersections to
intersections: `g(A ∩ B) = g(A) ∩ g(B)` (`gnomonic_image_inter`). Nothing about the shape of
`A` and `B` is used: they may be points, arcs, spherical polygons or any other sets.

For great-circle arcs the planar side is the intersection of two segments, decided by this
library's segment test (`intersectsS2_arc_iff`, `intersectsS2_arc_iff_intersectTest`).

The hypothesis cannot be dropped:

* antipodal points have the same image, `g(N) = g(-N) = 0`, so `{N}` and `{-N}` are disjoint
  on the sphere while their images meet (`not_intersectsS2_iff_of_antipodal`);
* on the equator (`z = 0`) the projection is not defined (Lean's `x / 0 = 0` sends every equator
  point to the origin), and `{(1, 0, 0)}`, `{(0, 1, 0)}` are disjoint while their images meet
  (`not_intersectsS2_iff_of_equator`).

Other hemispheres reduce to this one by a rotation, which is not stated here.
-/

namespace ComputationalGeometry

open Set Point3D

/-- Two sets of the sphere share a point. -/
def IntersectsS2 (A B : Set Point3D) : Prop := (A ∩ B).Nonempty

/-- Two sets of the plane share a point. -/
def IntersectsR2 (U V : Set Point2D) : Prop := (U ∩ V).Nonempty

/-- The gnomonic projection carries intersections in the upper hemisphere to intersections. -/
theorem gnomonic_image_inter {A B : Set Point3D} (hA : A ⊆ upperHemi) (hB : B ⊆ upperHemi) :
    gnomonic '' (A ∩ B) = gnomonic '' A ∩ gnomonic '' B :=
  (gnomonic_injOn.mono (union_subset hA hB)).image_inter subset_union_left subset_union_right

/-- **`Intersects_{S²}(A, B) ↔ Intersects_{ℝ²}(g(A), g(B))`** for sets in the open upper
hemisphere. -/
theorem intersectsS2_iff {A B : Set Point3D} (hA : A ⊆ upperHemi) (hB : B ⊆ upperHemi) :
    IntersectsS2 A B ↔ IntersectsR2 (gnomonic '' A) (gnomonic '' B) := by
  rw [IntersectsS2, IntersectsR2, ← gnomonic_image_inter hA hB, image_nonempty]

/-- For great-circle arcs, the planar side is segment intersection. -/
theorem intersectsS2_arc_iff {a b c d : Point3D} (ha : a ∈ upperHemi) (hb : b ∈ upperHemi)
    (hc : c ∈ upperHemi) (hd : d ∈ upperHemi) :
    IntersectsS2 (arc a b) (arc c d) ↔
      Intersects ⟨gnomonic a, gnomonic b⟩ ⟨gnomonic c, gnomonic d⟩ := by
  rw [intersectsS2_iff (arc_subset_upperHemi ha hb) (arc_subset_upperHemi hc hd),
    gnomonic_image_arc ha hb, gnomonic_image_arc hc hd]
  rfl

/-- … and so is decided by the classical segment intersection test on the images. -/
theorem intersectsS2_arc_iff_intersectTest {a b c d : Point3D} (ha : a ∈ upperHemi)
    (hb : b ∈ upperHemi) (hc : c ∈ upperHemi) (hd : d ∈ upperHemi) :
    IntersectsS2 (arc a b) (arc c d) ↔
      IntersectTest ⟨gnomonic a, gnomonic b⟩ ⟨gnomonic c, gnomonic d⟩ := by
  rw [intersectsS2_arc_iff ha hb hc hd, intersects_iff_intersectTest]

/-! ## The hemisphere hypothesis is needed -/

theorem gnomonic_neg (p : Point3D) : gnomonic (-p) = gnomonic p := by
  rw [← neg_one_smul ℝ p, gnomonic_smul (by norm_num)]

/-- **Antipodal points**: disjoint on the sphere, equal in the plane. -/
theorem not_intersectsS2_iff_of_antipodal :
    ¬ (IntersectsS2 {ez} {-ez} ↔ IntersectsR2 (gnomonic '' {ez}) (gnomonic '' {-ez})) := by
  have hne : ez ≠ -ez := by
    intro h; have := congrArg Point3D.z h; simp [ez] at this; linarith
  rw [IntersectsS2, IntersectsR2, (singleton_inter_eq_empty (s := ({-ez} : Set Point3D))).mpr
    (fun h => hne (mem_singleton_iff.mp h)), image_singleton, image_singleton, gnomonic_neg, inter_self]
  simp

/-- **Equator points**: disjoint on the sphere, both sent to the origin. -/
theorem not_intersectsS2_iff_of_equator :
    ¬ (IntersectsS2 {Point3D.mk 1 0 0} {Point3D.mk 0 1 0} ↔
      IntersectsR2 (gnomonic '' {Point3D.mk 1 0 0}) (gnomonic '' {Point3D.mk 0 1 0})) := by
  have hne : Point3D.mk 1 0 0 ≠ Point3D.mk 0 1 0 := by
    intro h; have := congrArg Point3D.x h; simp at this
  have hg : gnomonic (Point3D.mk 1 0 0) = gnomonic (Point3D.mk 0 1 0) := by
    apply Point2D.ext <;> simp [gnomonic]
  rw [IntersectsS2, IntersectsR2, (singleton_inter_eq_empty (s := ({Point3D.mk 0 1 0} : Set Point3D))).mpr
    (fun h => hne (mem_singleton_iff.mp h)), image_singleton, image_singleton, hg, inter_self]
  simp

end ComputationalGeometry
