import LeanComputationalGeometry.Space3D.Plane
import LeanComputationalGeometry.Space3D.Tetrahedron
import LeanComputationalGeometry.Space3D.InSphere
import LeanComputationalGeometry.Space3D.RayTriangle
import LeanComputationalGeometry.Space3D.Box
import LeanComputationalGeometry.Space3D.TriTri
import LeanComputationalGeometry.Space3D.Decomposition

/-!
# Three-dimensional geometry, worked

- the unit tetrahedron has `orient3dI = 1`; four corners of a square are coplanar, in Mathlib's
  sense, decided by `coplanarI`;
- the integer point-in-tetrahedron test, carried to `convexHull`; and the degenerate (coplanar)
  case where the four sign conditions accept a point far outside the hull;
- the in-sphere predicate inside, on and outside the circumsphere of a tetrahedron, and the
  resulting `Cospherical` statement;
- exact ray–triangle intersection, a miss, and the parallel in-plane case that the test does not
  decide;
- box intersection, the empty-box pitfall of the bare overlap test, and a bounding box;
- the triangle–triangle separation filter, and a disjoint pair it cannot separate;
- the Kuhn split of the unit cube into six tetrahedra.
-/

namespace ComputationalGeometry.Examples.Space3D

open ComputationalGeometry

/-! ## Orientation and coplanarity -/

def o : IPoint3 := ⟨0, 0, 0⟩
def ex : IPoint3 := ⟨1, 0, 0⟩
def ey : IPoint3 := ⟨0, 1, 0⟩
def ez : IPoint3 := ⟨0, 0, 1⟩
def exy : IPoint3 := ⟨1, 1, 0⟩

example : orient3dI o ex ey ez = 1 := by decide
example : orient3dI o ey ex ez = -1 := by decide
example : coplanarI o ex ey exy = true := by decide

/-- The four corners of the unit square are coplanar (Mathlib's `Coplanar`). -/
example : Coplanar ℝ ({o.toPoint3D, ex.toPoint3D, ey.toPoint3D, exy.toPoint3D} : Set Point3D) :=
  (coplanar_iff_coplanarI _ _ _ _).mpr (by decide)

/-- The unit tetrahedron's vertices are affinely independent. -/
example : AffineIndependent ℝ ![o.toPoint3D, ex.toPoint3D, ey.toPoint3D, ez.toPoint3D] :=
  (affineIndependent_iff_coplanarI_eq_false _ _ _ _).mpr (by decide)

/-! ## Point in tetrahedron -/

def t2 : IPoint3 := ⟨2, 0, 0⟩
def t3 : IPoint3 := ⟨0, 2, 0⟩
def t4 : IPoint3 := ⟨0, 0, 2⟩

example : orient3dI o t2 t3 t4 = 8 := by decide
example : tetraContainsTestI o t2 t3 t4 ⟨0, 1, 0⟩ = true := by decide
example : tetraContainsTestI o t2 t3 t4 ⟨1, 1, 1⟩ = false := by decide

/-- `(0, 1, 0)` is in the tetrahedron `0, 2e₁, 2e₂, 2e₃`. -/
example : (⟨0, 1, 0⟩ : IPoint3).toPoint3D ∈
    convexHull ℝ ({o.toPoint3D, t2.toPoint3D, t3.toPoint3D, t4.toPoint3D} : Set Point3D) :=
  (mem_convexHull_iff_tetraContainsTestI (by decide) _).mpr (by decide)

/-- `(1, 1, 1)` is not. -/
example : (⟨1, 1, 1⟩ : IPoint3).toPoint3D ∉
    convexHull ℝ ({o.toPoint3D, t2.toPoint3D, t3.toPoint3D, t4.toPoint3D} : Set Point3D) := by
  rw [mem_convexHull_iff_tetraContainsTestI (by decide)]
  decide

/-- Degenerate case: for the coplanar "tetrahedron" `0, e₁, e₂, e₁ + e₂` the four sign
conditions accept `(5, 5, 0)`, which is not in the hull. -/
example : tetraContainsTestI o ex ey exy ⟨5, 5, 0⟩ = true := by decide

example : (⟨5, 5, 0⟩ : IPoint3).toPoint3D ∉
    convexHull ℝ ({o.toPoint3D, ex.toPoint3D, ey.toPoint3D, exy.toPoint3D} : Set Point3D) := by
  intro h
  have hconv : Convex ℝ {p : Point3D | p.x ≤ 1} :=
    convex_halfSpace_le (f := Point3D.x) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1
  have hsub : ({o.toPoint3D, ex.toPoint3D, ey.toPoint3D, exy.toPoint3D} : Set Point3D) ⊆
      {p : Point3D | p.x ≤ 1} := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq,
      IPoint3.x_toPoint3D, o, ex, ey, exy]
    norm_num
  have := convexHull_min hsub hconv h
  simp only [Set.mem_ofPred_eq, IPoint3.x_toPoint3D] at this
  norm_num at this

/-! ## In-sphere -/

-- The circumsphere of `0, 2e₁, 2e₂, 2e₃` has centre `(1, 1, 1)` and squared radius `3`.
example : insphereI o t2 t3 t4 ⟨1, 1, 1⟩ > 0 := by decide
example : insphereI o t2 t3 t4 ⟨2, 2, 2⟩ = 0 := by decide
example : insphereI o t2 t3 t4 ⟨3, 3, 3⟩ < 0 := by decide

/-- `(2, 2, 2)` is on the circumsphere of `0, 2e₁, 2e₂, 2e₃`. -/
example : EuclideanGeometry.Cospherical ({o.toPoint3D, t2.toPoint3D, t3.toPoint3D, t4.toPoint3D,
    (⟨2, 2, 2⟩ : IPoint3).toPoint3D} : Set Point3D) := by
  rw [← insphere_eq_zero_iff_cospherical
    (by rw [orient3d_toPoint3D]; exact_mod_cast (by decide : orient3dI o t2 t3 t4 ≠ 0)),
    insphere_toPoint3D]
  exact_mod_cast (by decide : insphereI o t2 t3 t4 ⟨2, 2, 2⟩ = 0)

/-! ## Ray–triangle -/

def qa : QPoint3 := ⟨0, 0, 0⟩
def qb : QPoint3 := ⟨1, 0, 0⟩
def qc : QPoint3 := ⟨0, 1, 0⟩

example : mtDetQ ⟨0, 0, -1⟩ qa qb qc = 1 := by decide +kernel
example : mtTQ ⟨1/4, 1/4, 1⟩ ⟨0, 0, -1⟩ qa qb qc = 1 := by decide +kernel
example : mtUQ ⟨1/4, 1/4, 1⟩ ⟨0, 0, -1⟩ qa qb qc = 1/4 := by decide +kernel
example : mtVQ ⟨1/4, 1/4, 1⟩ ⟨0, 0, -1⟩ qa qb qc = 1/4 := by decide +kernel
example : rayHitsTriangleQ ⟨1/4, 1/4, 1⟩ ⟨0, 0, -1⟩ qa qb qc = true := by decide +kernel
example : rayHitsTriangleQ ⟨1, 1, 1⟩ ⟨0, 0, -1⟩ qa qb qc = false := by decide +kernel
-- pointing away from the triangle: `t < 0`
example : rayHitsTriangleQ ⟨1/4, 1/4, 1⟩ ⟨0, 0, 1⟩ qa qb qc = false := by decide +kernel

/-- The downward ray from `(1/4, 1/4, 1)` meets the triangle. -/
example : RayHitsTriangle (⟨1/4, 1/4, 1⟩ : QPoint3).toPoint3D (⟨0, 0, -1⟩ : QPoint3).toPoint3D
    qa.toPoint3D qb.toPoint3D qc.toPoint3D :=
  (rayHitsTriangle_iff_rayHitsTriangleQ _ _ _ _ _ (by decide +kernel)).mpr (by decide +kernel)

/-- Parallel case, undecided by the test: a ray in the triangle's plane crossing it. The test
answers `false` (because `det = 0`), yet the real ray meets the triangle. -/
example : mtDetQ ⟨1, 0, 0⟩ qa qb qc = 0 := by decide +kernel
example : rayHitsTriangleQ ⟨-1, 1/4, 0⟩ ⟨1, 0, 0⟩ qa qb qc = false := by decide +kernel

example : RayHitsTriangle (⟨-1, 1/4, 0⟩ : QPoint3).toPoint3D (⟨1, 0, 0⟩ : QPoint3).toPoint3D
    qa.toPoint3D qb.toPoint3D qc.toPoint3D := by
  refine ⟨1, zero_le_one, (mem_convexHull_triple_iff _ _ _ _).mpr ⟨0, 1/4, le_rfl, by norm_num,
    by norm_num, ?_⟩⟩
  apply Point3D.ext <;>
    simp [qa, qb, qc]

/-- Parallel case, off the plane: the ray misses. -/
example : ¬ RayHitsTriangle (⟨0, 0, 1⟩ : QPoint3).toPoint3D (⟨1, 0, 0⟩ : QPoint3).toPoint3D
    qa.toPoint3D qb.toPoint3D qc.toPoint3D := by
  apply not_rayHits_of_mtDet_eq_zero
  · rw [← mtDetQ_cast]; exact_mod_cast (by decide +kernel : mtDetQ ⟨1, 0, 0⟩ qa qb qc = 0)
  · simp [orient3d_def, qa, qb, qc]

/-! ## Boxes -/

def B₁ : IBox 3 := ⟨![0, 0, 0], ![2, 2, 2]⟩
def B₂ : IBox 3 := ⟨![1, 1, 1], ![3, 3, 3]⟩
def B₃ : IBox 3 := ⟨![3, 0, 0], ![4, 1, 1]⟩

example : B₁.Intersects B₂ := (IBox.intersects_iff_overlapTest _ _).mpr (by decide)
example : ¬ B₁.Intersects B₃ := by rw [IBox.intersects_iff_overlapTest]; decide

/-- The empty-box pitfall: `[5, 3]` is empty, yet the bare overlap condition with `[0, 10]`
holds; the full test (with nonemptiness) correctly says the boxes do not meet. -/
def E : IBox 1 := ⟨![5], ![3]⟩
def F : IBox 1 := ⟨![0], ![10]⟩

example : ∀ i, E.lo i ≤ F.hi i ∧ F.lo i ≤ E.hi i := by decide
example : ¬ E.Intersects F := by rw [IBox.intersects_iff_overlapTest]; decide

example : (bbox ![0, 0, 0] [![1, 2, 3], ![-1, 5, 0]]).lo = ![-1, 0, 0] := by decide
example : (bbox ![0, 0, 0] [![1, 2, 3], ![-1, 5, 0]]).hi = ![1, 5, 3] := by decide

/-! ## Triangle–triangle -/

def T₁a : IPoint3 := ⟨0, 0, 0⟩
def T₁b : IPoint3 := ⟨4, 0, 0⟩
def T₁c : IPoint3 := ⟨0, 4, 0⟩

/-- A triangle above the plane `z = 0` is separated from `T₁`. -/
example : ¬ TrianglesIntersect T₁a.toPoint3D T₁b.toPoint3D T₁c.toPoint3D
    (⟨0, 0, 1⟩ : IPoint3).toPoint3D (⟨1, 0, 2⟩ : IPoint3).toPoint3D
    (⟨0, 1, 3⟩ : IPoint3).toPoint3D :=
  not_intersect_of_separatedI (by decide)

/-- Incompleteness of the filter: this vertical triangle straddles the plane of `T₁` and `T₁`
straddles its plane, so `separatedI` is `false`, yet the triangles are disjoint (`y ≥ 10` versus
`y ≤ 4`). -/
example : separatedI T₁a T₁b T₁c ⟨1, 10, -1⟩ ⟨1, 10, 1⟩ ⟨1, 11, 0⟩ = false := by decide

example : ¬ TrianglesIntersect T₁a.toPoint3D T₁b.toPoint3D T₁c.toPoint3D
    (⟨1, 10, -1⟩ : IPoint3).toPoint3D (⟨1, 10, 1⟩ : IPoint3).toPoint3D
    (⟨1, 11, 0⟩ : IPoint3).toPoint3D := by
  rintro ⟨x, h₁, h₂⟩
  have hc₁ : Convex ℝ {p : Point3D | p.y ≤ 4} :=
    convex_halfSpace_le (f := Point3D.y) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 4
  have hc₂ : Convex ℝ {p : Point3D | 10 ≤ p.y} :=
    convex_halfSpace_ge (f := Point3D.y) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 10
  have k₁ := convexHull_min (t := {p : Point3D | p.y ≤ 4}) (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq,
      IPoint3.y_toPoint3D, T₁a, T₁b, T₁c]
    norm_num) hc₁ h₁
  have k₂ := convexHull_min (t := {p : Point3D | 10 ≤ p.y}) (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq,
      IPoint3.y_toPoint3D]
    norm_num) hc₂ h₂
  simp only [Set.mem_ofPred_eq] at k₁ k₂
  linarith

/-! ## The Kuhn split of the cube -/

example : kuhn.length = 6 := by decide
example : (kuhn.map ITetra.orient).sum = 6 := kuhn_sum_orient3dI

/-- The cube's centre lies in one of the six tetrahedra. -/
example : Point3D.mk (1/2) (1/2) (1/2) ∈ ⋃ T ∈ kuhn, T.toSet := by
  rw [← cube_eq_iUnion_kuhn]
  simp only [unitCube, Set.mem_ofPred_eq, Point3D.x_mk, Point3D.y_mk, Point3D.z_mk]
  norm_num

end ComputationalGeometry.Examples.Space3D
