import LeanComputationalGeometry.Circle

/-!
# Voronoi cells and Delaunay triangles

For a set of sites `S`, the Voronoi cell of a site `s` is the set of points at least as close to
`s` as to any site (`voronoiCell`). This file proves:

* `mem_voronoiCell_iff_halfPlanes`: the cell is the intersection of the closed half-planes
  `2 ⟪p, t - s⟫ ≤ |t|² - |s|²` bounded by the perpendicular bisectors, so it is convex
  (`convex_voronoiCell`) and closed (`isClosed_voronoiCell`), and contains its site;
* `IsNearest`: a nearest site of `q` is one whose cell contains `q` (`isNearest_iff_mem_voronoiCell`);
* `EmptyCircle S a b c`: no site lies strictly inside a circle through `a`, `b`, `c`. For a
  counterclockwise triangle this is the InCircle test `inCircle a b c q ≤ 0` for every site
  (`emptyCircle_iff_inCircle_nonpos`), the Delaunay condition;
* **Voronoi–Delaunay duality** (`circumcenter_mem_voronoiCell`): the circumcenter of an
  empty-circle triangle with vertices among the sites lies in the Voronoi cells of all three
  vertices, so it is a point where the three cells meet (a Voronoi vertex when the sites are in
  general position).

Cocircular sites are allowed: `inCircle = 0` is accepted by `EmptyCircle`, so Delaunay
triangulations need not be unique, and none of the statements here claims uniqueness.
-/

namespace ComputationalGeometry

open Point2D

/-- The Voronoi cell of `s` among the sites `S`. -/
def voronoiCell (S : Set Point2D) (s : Point2D) : Set Point2D :=
  {p | ∀ t ∈ S, dist p s ≤ dist p t}

theorem mem_voronoiCell_iff_sqDist {S : Set Point2D} {s p : Point2D} :
    p ∈ voronoiCell S s ↔ ∀ t ∈ S, sqDist p s ≤ sqDist p t := by
  simp only [voronoiCell, Set.mem_ofPred_eq, dist_le_dist_iff_sqDist]

/-- The bisector half-plane of `s` against `t`: the points at least as close to `s`. -/
theorem sqDist_le_iff_bisector (p s t : Point2D) :
    sqDist p s ≤ sqDist p t ↔ 2 * dot p (t - s) ≤ sqDist t 0 - sqDist s 0 := by
  simp only [sqDist, dot, x_sub, y_sub, x_zero, y_zero]
  constructor <;> intro h <;> nlinarith

/-- The Voronoi cell is the intersection of the bisector half-planes. -/
theorem mem_voronoiCell_iff_halfPlanes {S : Set Point2D} {s p : Point2D} :
    p ∈ voronoiCell S s ↔ ∀ t ∈ S, 2 * dot p (t - s) ≤ sqDist t 0 - sqDist s 0 := by
  rw [mem_voronoiCell_iff_sqDist]
  exact forall₂_congr fun t _ => sqDist_le_iff_bisector p s t

theorem self_mem_voronoiCell (S : Set Point2D) (s : Point2D) : s ∈ voronoiCell S s := by
  intro t _; simp

theorem convex_voronoiCell (S : Set Point2D) (s : Point2D) : Convex ℝ (voronoiCell S s) := by
  intro x hx y hy α β hα hβ hαβ
  rw [mem_voronoiCell_iff_halfPlanes] at hx hy ⊢
  intro t ht
  have h1 := hx t ht
  have h2 := hy t ht
  have hd : dot (α • x + β • y) (t - s) = α * dot x (t - s) + β * dot y (t - s) := by
    simp only [dot, x_add, y_add, x_smul, y_smul]; ring
  rw [hd]
  have e : (α + β) * (sqDist t 0 - sqDist s 0) = sqDist t 0 - sqDist s 0 := by rw [hαβ, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]

theorem isClosed_voronoiCell (S : Set Point2D) (s : Point2D) : IsClosed (voronoiCell S s) := by
  have : voronoiCell S s = ⋂ t ∈ S, {p | dist p s ≤ dist p t} := by
    ext p; simp [voronoiCell]
  rw [this]
  exact isClosed_biInter fun t _ => isClosed_le (by fun_prop) (by fun_prop)

/-- `s` is a nearest site of `q`. -/
def IsNearest (S : Set Point2D) (q s : Point2D) : Prop := s ∈ S ∧ ∀ t ∈ S, dist q s ≤ dist q t

theorem isNearest_iff_mem_voronoiCell {S : Set Point2D} {q s : Point2D} :
    IsNearest S q s ↔ s ∈ S ∧ q ∈ voronoiCell S s := Iff.rfl

/-! ## Empty circles and the Delaunay condition -/

/-- No site lies strictly inside a circle through `a`, `b`, `c`. -/
def EmptyCircle (S : Set Point2D) (a b c : Point2D) : Prop :=
  ∀ s : EuclideanGeometry.Sphere Point2D, a ∈ s → b ∈ s → c ∈ s → ∀ q ∈ S, s.radius ≤ dist q s.center

/-- **The Delaunay test.** For a counterclockwise triangle, the empty-circle condition is the
InCircle test against every site. -/
theorem emptyCircle_iff_inCircle_nonpos {S : Set Point2D} {a b c : Point2D}
    (h : 0 < orient a b c) : EmptyCircle S a b c ↔ ∀ q ∈ S, inCircle a b c q ≤ 0 := by
  obtain ⟨ha, hb, hc⟩ := mem_circumsphere h.ne'
  constructor
  · intro hE q hq
    have := hE _ ha hb hc q hq
    by_contra hpos
    exact absurd ((inCircle_pos_iff_sphere h ha hb hc q).mp (not_le.mp hpos)) (not_lt.mpr this)
  · intro hI s ha' hb' hc' q hq
    by_contra hlt
    have := (inCircle_pos_iff_sphere h ha' hb' hc' q).mpr (not_le.mp hlt)
    exact absurd (hI q hq) (not_le.mpr this)

/-- **Voronoi–Delaunay duality.** The circumcenter of an empty-circle triangle lies in the Voronoi
cells of its three vertices. -/
theorem circumcenter_mem_voronoiCell {S : Set Point2D} {a b c : Point2D} (h : orient a b c ≠ 0)
    (hE : EmptyCircle S a b c) :
    circumcenter a b c ∈ voronoiCell S a ∧ circumcenter a b c ∈ voronoiCell S b ∧
      circumcenter a b c ∈ voronoiCell S c := by
  obtain ⟨ha, hb, hc⟩ := mem_circumsphere h
  have key : ∀ t ∈ S, dist a (circumcenter a b c) ≤ dist t (circumcenter a b c) :=
    fun t ht => hE _ ha hb hc t ht
  have hbd : dist b (circumcenter a b c) = dist a (circumcenter a b c) :=
    (dist_eq_dist_iff_sqDist _ _ _ _).mpr (sqDist_circumcenter_b h)
  have hcd : dist c (circumcenter a b c) = dist a (circumcenter a b c) :=
    (dist_eq_dist_iff_sqDist _ _ _ _).mpr (sqDist_circumcenter_c h)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [dist_comm, dist_comm _ t]; exact key t ht
  · rw [dist_comm, dist_comm _ t, hbd]; exact key t ht
  · rw [dist_comm, dist_comm _ t, hcd]; exact key t ht

end ComputationalGeometry
