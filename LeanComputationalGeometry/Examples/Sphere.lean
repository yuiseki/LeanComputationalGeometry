import LeanComputationalGeometry.Sphere.Basic
import LeanComputationalGeometry.Foundation

/-!
# The sphere, worked

- the gnomonic image of `(1, 2, 2)` (direction of the unit vector `(1, 2, 2) / 3`) is `(1/2, 1)`;
- the north pole maps to the origin of the plane and back;
- the arc between the poles is just the two poles (antipodal degeneracy);
- the orientation of three points of the plane is the spatial orientation of their lifts.
-/

namespace ComputationalGeometry.Examples.Sphere

open ComputationalGeometry

example : gnomonic (Point3D.mk 1 2 2) = Point2D.mk (1 / 2) 1 := by
  apply Point2D.ext <;> simp [gnomonic]

theorem ez_mem : ez ∈ S2 := by
  rw [mem_S2_iff]; simp [ez]

example : gnomonic ez = 0 := by
  apply Point2D.ext <;> simp [gnomonic, ez]

example : gnomonicInv (gnomonic ez) = ez := gnomonicInv_gnomonic ⟨ez_mem, by simp [ez]⟩

example : arc ez (-ez) = {ez, -ez} := arc_antipodal ez_mem

example (a b c : Point2D) : orient a b c = orientN 2 ![a, b, c] := orient_eq_orientN a b c

end ComputationalGeometry.Examples.Sphere
