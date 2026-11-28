import LeanComputationalGeometry.ExactVoronoi

/-!
# Delaunay triangles: duality and a brute-force construction

* `emptyCircle_of_mem_voronoiCell`: the converse of `circumcenter_mem_voronoiCell`. A point in the
  Voronoi cells of three non-collinear sites `a, b, c` is their circumcenter, and the triangle has
  an empty circle. Together: **a non-collinear triple of sites is an empty-circle triangle iff
  its three Voronoi cells share a point** (`emptyCircle_iff_voronoi`), the Voronoi vertex.
* `delaunayBruteI`: all index triples `(i, j, k)` with `i < j`, `i < k` (the least index first,
  so each triangle appears once per choice of indices) turning counterclockwise with an empty
  circle, by brute force in `O(n⁴)` InCircle tests. It is sound and complete for the empty-circle
  property: a triple is listed iff it is such a triangle (`mem_delaunayBruteI_iff`), and the list
  passes the certificate check (`checkDelaunayI_delaunayBruteI`).

Degenerate inputs, shown in `Examples/Delaunay.lean`: for four cocircular points all four
triangles are listed, and they overlap, so the output is not a triangulation; both diagonals'
triangulations pass `checkDelaunayI`; repeated sites give repeated triangles; collinear sites give
none. That the output tiles the convex hull when no four sites are cocircular (general position)
is not proved here: it needs the point-set triangulation certificate (see the ledger).
-/

namespace ComputationalGeometry

open Point2D

/-- **Converse duality.** A common point of the Voronoi cells of three non-collinear sites is the
centre of an empty circle through them. -/
theorem emptyCircle_of_mem_voronoiCell {S : Set Point2D} {a b c p : Point2D} (h : orient a b c ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (pa : p ∈ voronoiCell S a) (pb : p ∈ voronoiCell S b)
    (pc : p ∈ voronoiCell S c) : EmptyCircle S a b c := by
  have hab : dist p a = dist p b := le_antisymm (pa b hb) (pb a ha)
  have hac : dist p a = dist p c := le_antisymm (pa c hc) (pc a ha)
  let s : EuclideanGeometry.Sphere Point2D := ⟨p, dist a p⟩
  have hsa : a ∈ s := by simp [s, EuclideanGeometry.mem_sphere]
  have hsb : b ∈ s := by
    simp only [s, EuclideanGeometry.mem_sphere]; rw [dist_comm b, dist_comm a, hab]
  have hsc : c ∈ s := by
    simp only [s, EuclideanGeometry.mem_sphere]; rw [dist_comm c, dist_comm a, hac]
  intro t ta tb tc q hq
  have hcen : t.center = p := by
    rw [center_eq_of_mem h ta tb tc, ← center_eq_of_mem h hsa hsb hsc]
  have hrad : t.radius = dist a p := by
    rw [← EuclideanGeometry.mem_sphere.mp ta, hcen]
  rw [hrad, hcen, dist_comm a, dist_comm q]
  exact pa q hq

/-- **Voronoi–Delaunay duality.** Three non-collinear sites span an empty-circle triangle iff
their Voronoi cells share a point. -/
theorem emptyCircle_iff_voronoi {S : Set Point2D} {a b c : Point2D} (h : orient a b c ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    EmptyCircle S a b c ↔
      ∃ p, p ∈ voronoiCell S a ∧ p ∈ voronoiCell S b ∧ p ∈ voronoiCell S c := by
  constructor
  · intro hE; exact ⟨_, circumcenter_mem_voronoiCell h hE⟩
  · rintro ⟨p, pa, pb, pc⟩; exact emptyCircle_of_mem_voronoiCell h ha hb hc pa pb pc

/-- All index triples, least index first. -/
def indexTriples (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j => (List.range n).filterMap fun k =>
    if i < j ∧ i < k ∧ j ≠ k then some (i, j, k) else none

theorem mem_indexTriples {n : Nat} {t : Nat × Nat × Nat} :
    t ∈ indexTriples n ↔ t.1 < t.2.1 ∧ t.1 < t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.1 < n ∧ t.2.2 < n := by
  obtain ⟨i, j, k⟩ := t
  simp only [indexTriples, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨i', hi, j', hj, k', hk, ⟨h1, h2, h3⟩, he⟩
    cases he; exact ⟨h1, h2, h3, hj, hk⟩
  · rintro ⟨h1, h2, h3, hj, hk⟩
    exact ⟨i, by omega, j, hj, k, hk, ⟨h1, h2, h3⟩, rfl⟩

/-- **Brute-force Delaunay triangles.** -/
def delaunayBruteI (S : List IPoint) : List (Nat × Nat × Nat) :=
  (indexTriples S.length).filter fun t => checkDelaunayI S [t]

theorem checkDelaunayI_delaunayBruteI (S : List IPoint) :
    checkDelaunayI S (delaunayBruteI S) = true := by
  simp only [checkDelaunayI, List.all_eq_true, delaunayBruteI, List.mem_filter] at *
  intro t ht
  have := ht.2
  simpa [checkDelaunayI] using this

/-- **Soundness and completeness** of the brute-force construction: a least-index-first triple
of sites is listed iff it turns counterclockwise and has an empty circle. -/
theorem mem_delaunayBruteI_iff (S : List IPoint) (i j k : Nat) :
    (i, j, k) ∈ delaunayBruteI S ↔ i < j ∧ i < k ∧ j ≠ k ∧
      ∃ (hi : i < S.length) (hj : j < S.length) (hk : k < S.length),
        0 < orientI S[i] S[j] S[k] ∧
          EmptyCircle (ptSet S) S[i].toPoint2D S[j].toPoint2D S[k].toPoint2D := by
  simp only [delaunayBruteI, List.mem_filter, mem_indexTriples, checkDelaunayI, List.all_cons,
    List.all_nil, Bool.and_true]
  constructor
  · rintro ⟨⟨h1, h2, h3, hj, hk⟩, hc⟩
    have hi : i < S.length := by omega
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨h1, h2, h3, hi, hj, hk, hc.1, (emptyCircleI_iff hc.1).mp hc.2⟩
  · rintro ⟨h1, h2, h3, hi, hj, hk, ho, hE⟩
    refine ⟨⟨h1, h2, h3, hj, hk⟩, ?_⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ho, (emptyCircleI_iff ho).mpr hE⟩

end ComputationalGeometry
