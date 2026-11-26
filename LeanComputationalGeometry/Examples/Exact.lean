import LeanComputationalGeometry.ExactEarClip

/-!
# Exact integer-coordinate geometry

Worked examples on `ℤ` coordinates (`Exact.lean`, `ExactPolygon.lean`,
`ExactEarClip.lean`), evaluated by `decide` and carried across `IPoint.toPoint2D`
and `toRawPolygon` to statements about the real plane:

- segment crossing, endpoint contact, collinear overlap, and triangle membership;
- signed area, winding numbers, boundary and region checks on the unit square
  and the L-shaped hexagon;
- deciding simplicity (`isSimpleI_iff`): the square, the L, a hexagon with
  consecutive collinear vertices, and the 9-vertex comb pass, while a
  self-crossing bowtie and a ring doubling back along an edge are rejected;
- executable ear clipping (`earClipI`) and external certificate checking
  (`checkTriangulationI`), turned into exact region coverage and disjoint
  triangle interiors on `Point2D` by `earClipI_region_and_disjoint`.
-/

namespace ComputationalGeometry.Examples.Exact

open ComputationalGeometry

/-! ## Segments and triangles -/

def diag₁ : ISegment := ⟨⟨0, 0⟩, ⟨2, 2⟩⟩
def diag₂ : ISegment := ⟨⟨0, 2⟩, ⟨2, 0⟩⟩
def cornerEdge : ISegment := ⟨⟨2, 2⟩, ⟨4, 0⟩⟩

example : orientI ⟨0, 0⟩ ⟨2, 0⟩ ⟨0, 2⟩ = 4 := by decide
example : crossTestI diag₁ diag₂ = true := by decide
example : ProperlyIntersect diag₁.toSegment diag₂.toSegment :=
  (properlyIntersect_iff_crossTestI diag₁ diag₂).mpr (by decide)

/-- Two edges meeting at `(2, 2)` intersect, though not properly. -/
example : crossTestI diag₁ cornerEdge = false ∧ intersectTestI diag₁ cornerEdge = true := by
  decide

example : Intersects diag₁.toSegment cornerEdge.toSegment :=
  (intersects_iff_intersectTestI diag₁ cornerEdge).mpr (by decide)

def triI : ITriangle := ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩⟩

example : triI.isCCW = true := by decide
example : (⟨1, 1⟩ : IPoint).toPoint2D ∈ interior triI.toTriangle.toSet :=
  (triI.mem_interior_toSet_iff (by decide) ⟨1, 1⟩).mpr (by decide)
example : (⟨2, 2⟩ : IPoint).toPoint2D ∈ triI.toTriangle.toSet ∧
    (⟨2, 2⟩ : IPoint).toPoint2D ∉ interior triI.toTriangle.toSet :=
  ⟨(triI.mem_toSet_iff (by decide) ⟨2, 2⟩).mpr (by decide),
    fun h => absurd ((triI.mem_interior_toSet_iff (by decide) ⟨2, 2⟩).mp h) (by decide)⟩

/-! ## Polygons: signed area, winding, simplicity and ear clipping -/

/-- The `2 × 2` square, so `(1, 1)` is an integer interior point. -/
def square2I : List IPoint := [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩]

/-- The concave L-shaped hexagon on `[0, 2] × [0, 2]`. -/
def ellI : List IPoint := [⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨0, 2⟩]

/-- The clockwise L-shaped hexagon. -/
def ellCWI : List IPoint := ellI.reverse

/-- A hexagon with two vertices going straight on along sides of `[0, 2] × [0, 2]`. -/
def squareMidI : List IPoint := [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨0, 2⟩]

/-- The 9-vertex comb with three teeth and three reflex vertices. -/
def combI : List IPoint :=
  [⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 2⟩, ⟨5, 1⟩, ⟨4, 2⟩, ⟨3, 1⟩, ⟨2, 2⟩, ⟨1, 1⟩, ⟨0, 2⟩]

/-- A self-crossing bowtie: not simple. -/
def bowtieI : List IPoint := [⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩]

/-- Consecutive edges folding back over `(2, 0)`: not simple. -/
def foldbackI : List IPoint := [⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩]

example : signedArea2I square2I = 8 ∧ signedArea2I ellI = 6 ∧ signedArea2I ellCWI = -6 := by
  decide

example : windingNumberI square2I ⟨1, 1⟩ = 1 ∧ onBoundaryI square2I ⟨1, 1⟩ = false ∧
    inRegionI square2I ⟨1, 1⟩ = true := by decide

example : onBoundaryI ellI ⟨1, 0⟩ = true ∧ inRegionI ellI ⟨1, 0⟩ = true := by decide

/-- `(2, 2)` lies in the notch of the L: off the boundary, winding number `0`. -/
example : (⟨2, 2⟩ : IPoint).toPoint2D ∉ (toRawPolygon ellI).region := by
  rw [region_toRawPolygon]
  decide

/-- Simplicity decided by `decide` and lifted to `RawPolygon.IsSimple`. -/
theorem square2I_isSimple : (toRawPolygon square2I).IsSimple :=
  (isSimpleI_iff square2I).mpr (by decide)

theorem ellI_isSimple : (toRawPolygon ellI).IsSimple :=
  (isSimpleI_iff ellI).mpr (by decide)

theorem squareMidI_isSimple : (toRawPolygon squareMidI).IsSimple :=
  (isSimpleI_iff squareMidI).mpr (by decide)

theorem combI_isSimple : (toRawPolygon combI).IsSimple :=
  (isSimpleI_iff combI).mpr (by decide)

theorem bowtieI_not_isSimple : ¬ (toRawPolygon bowtieI).IsSimple := by
  rw [isSimpleI_iff]
  decide

theorem foldbackI_not_isSimple : ¬ (toRawPolygon foldbackI).IsSimple := by
  rw [isSimpleI_iff]
  decide

/-! ## Executable ear clipping and certificate verification -/

example : earClipI square2I = some [(3, 0, 1), (1, 2, 3)] := by decide
example : earClipI ellI = some [(0, 1, 2), (0, 2, 3), (5, 0, 3), (3, 4, 5)] := by decide
example : earClipI ellCWI = none := by decide

example : (earClipI combI).map List.length = some 7 := by decide
example : checkTriangulationI ellI [(0, 1, 2), (0, 2, 3), (5, 0, 3), (3, 4, 5)] = true := by
  decide

/-- End-to-end: `isSimpleI` and `earClipI` on `combI` yield a verified real
triangulation of `toRawPolygon combI` covering its region with disjoint
triangle interiors. -/
theorem combI_triangulation_spec :
    ∃ ts : List (Nat × Nat × Nat),
      earClipI combI = some ts ∧
      (toRawPolygon combI).IsSimple ∧
      ∃ tsFin : List (Fin (toRawPolygon combI).n × Fin (toRawPolygon combI).n ×
          Fin (toRawPolygon combI).n),
        (tsFin.map fun t => (t.1.val, t.2.1.val, t.2.2.val)) = ts ∧
        (toRawPolygon combI).IsTriangulation tsFin ∧
        (∀ p : Point2D, p ∈ (toRawPolygon combI).region ↔
          ∃ t ∈ tsFin, p ∈ ((toRawPolygon combI).idxTriangle t).toSet) ∧
        tsFin.Pairwise fun t t' =>
          Disjoint (interior ((toRawPolygon combI).idxTriangle t).toSet)
            (interior ((toRawPolygon combI).idxTriangle t').toSet) := by
  refine ⟨_, rfl, earClipI_region_and_disjoint (ps := combI) (by decide) rfl⟩

end ComputationalGeometry.Examples.Exact
