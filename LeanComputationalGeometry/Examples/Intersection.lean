import LeanComputationalGeometry.Space3D.Intersection

/-!
# The complete intersection tests on degenerate configurations

Each example is decided by the kernel (`decide +kernel`) and turned into a
statement about the real closed triangles or rays by `triTriQ_iff` and
`rayTriQ_iff`.
-/

namespace ComputationalGeometry.IntersectionExamples

open ComputationalGeometry

def o : QPoint3 := ⟨0, 0, 0⟩
def ex : QPoint3 := ⟨4, 0, 0⟩
def ey : QPoint3 := ⟨0, 4, 0⟩

/-! ## Triangle–triangle -/

/-- The straddling configuration that the plane-separation filter cannot
decide (`Examples/Space3D.lean`): the complete test says disjoint. -/
example : ¬ TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨1, 10, -1⟩ : QPoint3).toPoint3D (⟨1, 10, 1⟩ : QPoint3).toPoint3D
    (⟨1, 11, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- A vertical triangle piercing the base triangle. -/
example : TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨1, 1, -1⟩ : QPoint3).toPoint3D (⟨1, 1, 1⟩ : QPoint3).toPoint3D
    (⟨1, 2, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- Coplanar, partial overlap. -/
example : TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨1, 1, 0⟩ : QPoint3).toPoint3D (⟨5, 1, 0⟩ : QPoint3).toPoint3D
    (⟨1, 5, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- Coplanar, containment. -/
example : TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨1, 1, 0⟩ : QPoint3).toPoint3D (⟨2, 1, 0⟩ : QPoint3).toPoint3D
    (⟨1, 2, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- Coplanar, disjoint. -/
example : ¬ TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨3, 3, 0⟩ : QPoint3).toPoint3D (⟨5, 3, 0⟩ : QPoint3).toPoint3D
    (⟨3, 5, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- Contact at a single vertex. -/
example : TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨4, 0, 0⟩ : QPoint3).toPoint3D (⟨5, 0, 1⟩ : QPoint3).toPoint3D
    (⟨5, 1, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- Contact along an edge (two triangles of a mesh). -/
example : TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨4, 0, 0⟩ : QPoint3).toPoint3D (⟨0, 4, 0⟩ : QPoint3).toPoint3D
    (⟨4, 4, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- A triangle degenerated to a segment, crossing the base triangle. -/
example : TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨1, 1, -1⟩ : QPoint3).toPoint3D (⟨1, 1, 1⟩ : QPoint3).toPoint3D
    (⟨1, 1, 1⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-- A triangle degenerated to a point just off the base triangle. -/
example : ¬ TrianglesIntersect o.toPoint3D ex.toPoint3D ey.toPoint3D
    (⟨3, 3, 0⟩ : QPoint3).toPoint3D (⟨3, 3, 0⟩ : QPoint3).toPoint3D
    (⟨3, 3, 0⟩ : QPoint3).toPoint3D := by
  rw [← triTriQ_iff]; decide +kernel

/-! ## Ray–triangle -/

/-- The in-plane ray that the Möller–Trumbore test leaves undecided
(`det = 0`): the complete test says it hits. -/
example : RayHitsTriangle (⟨-1, 1, 0⟩ : QPoint3).toPoint3D (⟨1, 0, 0⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

/-- An in-plane ray that passes beside the triangle. -/
example : ¬ RayHitsTriangle (⟨-1, 5, 0⟩ : QPoint3).toPoint3D (⟨1, 0, 0⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

/-- An in-plane ray pointing away from the triangle. -/
example : ¬ RayHitsTriangle (⟨-1, 1, 0⟩ : QPoint3).toPoint3D (⟨-1, 0, 0⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

/-- Parallel to the plane, above it. -/
example : ¬ RayHitsTriangle (⟨1, 1, 1⟩ : QPoint3).toPoint3D (⟨1, 0, 0⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

/-- Starting inside the triangle, pointing up: the origin itself is a hit. -/
example : RayHitsTriangle (⟨1, 1, 0⟩ : QPoint3).toPoint3D (⟨0, 0, 1⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

/-- Starting on an edge. -/
example : RayHitsTriangle (⟨2, 0, 0⟩ : QPoint3).toPoint3D (⟨0, -1, 0⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

/-- The zero direction: a hit exactly when the origin is in the triangle. -/
example : RayHitsTriangle (⟨1, 1, 0⟩ : QPoint3).toPoint3D (⟨0, 0, 0⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

example : ¬ RayHitsTriangle (⟨1, 1, 1⟩ : QPoint3).toPoint3D (⟨0, 0, 0⟩ : QPoint3).toPoint3D
    o.toPoint3D ex.toPoint3D ey.toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

/-- A degenerate (segment) triangle hit by a transversal ray. -/
example : RayHitsTriangle (⟨1, 1, 1⟩ : QPoint3).toPoint3D (⟨0, 0, -1⟩ : QPoint3).toPoint3D
    o.toPoint3D (⟨2, 2, 0⟩ : QPoint3).toPoint3D (⟨2, 2, 0⟩ : QPoint3).toPoint3D := by
  rw [← rayTriQ_iff]; decide +kernel

end ComputationalGeometry.IntersectionExamples
