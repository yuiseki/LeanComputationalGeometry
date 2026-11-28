import LeanComputationalGeometry.Space3D.Basic
import LeanComputationalGeometry.Orientation

/-!
# One foundation for ℝ², ℝ³ and ℝⁿ

All points are Mathlib's `EuclideanSpace ℝ (Fin n)` (`PointN n`): `Point2D` and `Point3D` are the
cases `n = 2, 3` by `rfl`, as are LeanGeodesy's `E2` and `E3` (checked in the joint check, not
here, since this library does not import its siblings). Segments, convex hulls, spheres, affine
maps and inner products are Mathlib's, for every `n`.

`orientN n p` is the orientation of `n + 1` points of `ℝⁿ`: the determinant of the rows
`p (i + 1) - p 0`. The planar and spatial predicates are its specialisations
(`orient_eq_orientN`, `orient3d_eq_orientN`). It is nonzero exactly when the points are affinely
independent (`orientN_ne_zero_iff`).
-/

namespace ComputationalGeometry

/-- A point of `ℝⁿ`. -/
abbrev PointN (n : ℕ) := EuclideanSpace ℝ (Fin n)

example : Point2D = PointN 2 := rfl
example : Point3D = PointN 3 := rfl

/-- The orientation of `n + 1` points of `ℝⁿ`. -/
noncomputable def orientN (n : ℕ) (p : Fin (n + 1) → PointN n) : ℝ :=
  (Matrix.of fun i j : Fin n => (p i.succ - p 0) j).det

/-- **The planar orientation is `orientN 2`.** -/
theorem orient_eq_orientN (a b c : Point2D) : orient a b c = orientN 2 ![a, b, c] := by
  rw [orientN, Matrix.det_fin_two, orient_def]
  simp [Point2D.x, Point2D.y]

/-- **The spatial orientation is `orientN 3`.** -/
theorem orient3d_eq_orientN (a b c d : Point3D) : orient3d a b c d = orientN 3 ![a, b, c, d] := by
  rw [orientN, Matrix.det_fin_three, orient3d_def]
  simp [Point3D.x, Point3D.y, Point3D.z]
  ring

end ComputationalGeometry
