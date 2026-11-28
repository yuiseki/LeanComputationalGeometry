import LeanComputationalGeometry.Space3D.Basic

/-!
# Exact integer coordinates in space

A computable layer on `ℤ` coordinates, linked to the real one only through the cast
`IPoint3.toPoint3D`. Proved here:

* `orient3dI` is `orient3d` (`orient3d_toPoint3D`);
* the Boolean `coplanarI` decides Mathlib's `Coplanar` (`coplanar_iff_coplanarI`) and its negation
  decides `AffineIndependent` (`affineIndependent_iff_coplanarI_eq_false`).

All arithmetic is exact (`Int`), so there is no floating point.
-/

namespace ComputationalGeometry

/-- A point of space with integer coordinates. -/
structure IPoint3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace IPoint3

/-- The point of space with these coordinates. -/
noncomputable def toPoint3D (a : IPoint3) : Point3D := Point3D.mk a.x a.y a.z

@[simp] theorem x_toPoint3D (a : IPoint3) : a.toPoint3D.x = (a.x : ℝ) := rfl
@[simp] theorem y_toPoint3D (a : IPoint3) : a.toPoint3D.y = (a.y : ℝ) := rfl
@[simp] theorem z_toPoint3D (a : IPoint3) : a.toPoint3D.z = (a.z : ℝ) := rfl

theorem toPoint3D_injective : Function.Injective toPoint3D := by
  intro a b h
  have hx := congrArg Point3D.x h
  have hy := congrArg Point3D.y h
  have hz := congrArg Point3D.z h
  simp only [x_toPoint3D, y_toPoint3D, z_toPoint3D, Int.cast_inj] at hx hy hz
  cases a; cases b; simp_all

end IPoint3

/-- The orientation of four integer points, exactly. -/
def orient3dI (a b c d : IPoint3) : Int :=
  (b.x - a.x) * ((c.y - a.y) * (d.z - a.z) - (c.z - a.z) * (d.y - a.y)) +
  (b.y - a.y) * ((c.z - a.z) * (d.x - a.x) - (c.x - a.x) * (d.z - a.z)) +
  (b.z - a.z) * ((c.x - a.x) * (d.y - a.y) - (c.y - a.y) * (d.x - a.x))

theorem orient3d_toPoint3D (a b c d : IPoint3) :
    orient3d a.toPoint3D b.toPoint3D c.toPoint3D d.toPoint3D = (orient3dI a b c d : ℝ) := by
  simp only [orient3d_def, orient3dI, IPoint3.x_toPoint3D, IPoint3.y_toPoint3D,
    IPoint3.z_toPoint3D]
  push_cast
  ring

/-- The four integer points are coplanar. -/
def coplanarI (a b c d : IPoint3) : Bool := orient3dI a b c d == 0

theorem coplanar_iff_coplanarI (a b c d : IPoint3) :
    Coplanar ℝ ({a.toPoint3D, b.toPoint3D, c.toPoint3D, d.toPoint3D} : Set Point3D) ↔
      coplanarI a b c d = true := by
  rw [← orient3d_eq_zero_iff_coplanar, orient3d_toPoint3D, coplanarI, beq_iff_eq]
  exact_mod_cast Iff.rfl

theorem affineIndependent_iff_coplanarI_eq_false (a b c d : IPoint3) :
    AffineIndependent ℝ ![a.toPoint3D, b.toPoint3D, c.toPoint3D, d.toPoint3D] ↔
      coplanarI a b c d = false := by
  rw [← orient3d_ne_zero_iff_affineIndependent, ne_eq, orient3d_eq_zero_iff_coplanar,
    coplanar_iff_coplanarI, Bool.not_eq_true]

end ComputationalGeometry
