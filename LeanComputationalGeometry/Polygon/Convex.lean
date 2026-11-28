import LeanComputationalGeometry.Polygon.Ear
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# Convex polygons

A ring is a *convex polygon* here when it turns left at every vertex
(`RawPolygon.LocallyConvex`: every vertex is a `ConvexVertex`) and every vertex lies on the left
of, or on, the line of every edge (`RawPolygon.VerticesLeft`). Its region is the intersection of
the closed half-planes on the left of its edges (`RawPolygon.halfPlanes`).

* `cone_of_orient_nonneg`: on the left of both edges at a left turn is the angular cone spanned by
  the two edges;
* `mem_convexHull_of_mem_halfPlanes`: a point on the left of every edge of a ring that turns left
  everywhere lies in the convex hull of the vertices. The proof separates the point from the
  hull (Mathlib's `geometric_hahn_banach_point_closed`), takes the vertex where the separating
  functional is least, and finds the point in the cone there;
* `halfPlanes_eq_convexHull`: for a convex polygon the half-plane intersection is Mathlib's
  `convexHull ℝ` of the vertices.

Local convexity alone does not make a convex polygon: a pentagram turns left at every vertex.
`mem_convexHull_of_mem_halfPlanes` needs only local convexity; the converse inclusion needs
`VerticesLeft`, which the pentagram fails.
-/

namespace ComputationalGeometry

open Point2D

/-- On the left of both edges at a strict left turn `a → h → b` is the cone at `h` spanned by
`a - h` and `b - h`. -/
theorem cone_of_orient_nonneg {a h b x : Point2D} (hturn : 0 < orient a h b)
    (h₁ : 0 ≤ orient a h x) (h₂ : 0 ≤ orient h b x) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = h + s • (a - h) + t • (b - h) := by
  set D := orient a h b with hD
  refine ⟨orient h b x / D, orient a h x / D, div_nonneg h₂ hturn.le, div_nonneg h₁ hturn.le, ?_⟩
  have hD' : D ≠ 0 := hturn.ne'
  apply Point2D.ext
  · simp only [hD, orient, cross, x_add, x_smul, x_sub, y_sub] at hD' ⊢
    field_simp
    ring
  · simp only [hD, orient, cross, y_add, y_smul, x_sub, y_sub] at hD' ⊢
    field_simp
    ring

namespace RawPolygon

variable (P : RawPolygon)

/-- The ring turns left at every vertex. -/
def LocallyConvex : Prop := ∀ i, P.ConvexVertex i

/-- Every vertex lies on the left of, or on, the line of every edge. -/
def VerticesLeft : Prop := ∀ i j, 0 ≤ orient (P.vertex i) (P.vertex (P.next i)) (P.vertex j)

/-- The points on the left of, or on, the line of every edge. -/
def halfPlanes : Set Point2D := {p | ∀ i, 0 ≤ orient (P.vertex i) (P.vertex (P.next i)) p}

variable {P}

theorem convex_halfPlanes : Convex ℝ P.halfPlanes := by
  intro x hx y hy α β hα hβ hαβ i
  obtain rfl : α = 1 - β := by linarith
  have hx := hx i
  have hy := hy i
  show 0 ≤ orient _ _ ((1 - β) • x + β • y)
  rw [orient_lineMap]
  nlinarith

/-- **A ring turning left everywhere contains its half-plane intersection in its convex hull.**
-/
theorem mem_convexHull_of_mem_halfPlanes (hP : P.LocallyConvex) (hn : 0 < P.n) {p : Point2D}
    (hp : p ∈ P.halfPlanes) : p ∈ convexHull ℝ (Set.range P.vertex) := by
  by_contra hnot
  have hclosed : IsClosed (convexHull ℝ (Set.range P.vertex)) :=
    (Set.finite_range P.vertex).isClosed_convexHull ℝ
  obtain ⟨f, u, hfp, hfK⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => f (P.vertex i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hturn : 0 < orient (P.vertex (P.prev k)) (P.vertex k) (P.vertex (P.next k)) := hP k
  have h₁ : 0 ≤ orient (P.vertex (P.prev k)) (P.vertex k) p := by
    have := hp (P.prev k); rwa [next_prev] at this
  obtain ⟨s, t, hs, ht, hx⟩ := cone_of_orient_nonneg hturn h₁ (hp k)
  have ha := hk (P.prev k) (Finset.mem_univ _)
  have hb := hk (P.next k) (Finset.mem_univ _)
  have hval : f p = f (P.vertex k) + s * (f (P.vertex (P.prev k)) - f (P.vertex k)) +
      t * (f (P.vertex (P.next k)) - f (P.vertex k)) := by
    rw [hx, map_add, map_add, map_smul, map_smul, map_sub, map_sub, smul_eq_mul, smul_eq_mul]
  have hkK : u < f (P.vertex k) := hfK _ (subset_convexHull ℝ _ ⟨k, rfl⟩)
  nlinarith [mul_nonneg hs (sub_nonneg.mpr ha), mul_nonneg ht (sub_nonneg.mpr hb)]

/-- **The region of a convex polygon.** For a convex polygon, the intersection of the half-planes
on the left of its edges is the convex hull of its vertices. -/
theorem halfPlanes_eq_convexHull (hP : P.LocallyConvex) (hV : P.VerticesLeft) (hn : 0 < P.n) :
    P.halfPlanes = convexHull ℝ (Set.range P.vertex) := by
  apply Set.Subset.antisymm
  · exact fun p hp => mem_convexHull_of_mem_halfPlanes hP hn hp
  · apply convexHull_min _ convex_halfPlanes
    rintro _ ⟨j, rfl⟩ i
    exact hV i j

/-- Every point of a set that lies on the left of every edge of a ring turning left everywhere,
whose vertices come from the set, has the same convex hull as the ring's vertices. -/
theorem convexHull_eq_of_subset_halfPlanes (hP : P.LocallyConvex) (hn : 0 < P.n)
    {S : Set Point2D} (hsub : Set.range P.vertex ⊆ S) (hS : S ⊆ P.halfPlanes) :
    convexHull ℝ S = convexHull ℝ (Set.range P.vertex) := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    exact fun p hp => mem_convexHull_of_mem_halfPlanes hP hn (hS hp)
  · exact convexHull_mono hsub

end RawPolygon

end ComputationalGeometry
