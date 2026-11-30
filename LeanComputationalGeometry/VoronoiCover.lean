import LeanComputationalGeometry.Clip
import LeanComputationalGeometry.Voronoi

/-!
# Exact covering radii through Voronoi cells

Sites `S` cover a region `K` at squared radius `R` when every point of `K` is
within squared distance `R` of some site. The covering radius of a convex
polygon is computed here exactly, with matching upper and lower bounds.

## The general principle (`covers_of_pieces`, `exact_of_cells`)

If `K` is covered by convex pieces, each assigned a site, and every generator
of a piece is within `R` of its site, the sites cover `K` at `R` (balls are
convex). If moreover every piece lies in the Voronoi cell of its site and its
generators lie in `K`, a generator attaining `R` is a point of `K` whose nearest
site is at squared distance exactly `R`, so no smaller radius covers.

## The computation

For a convex polygon `K = conv A` (`A` a list of rational points, any order,
repeats allowed) and rational sites `S`:

* `bisectQ s t`: two rational points whose half-plane `0 ≤ orient` is exactly
  the set of points at least as close to `s` as to `t` (`orient_bisectQ`,
  `mem_halfPlane_bisectQ`).
* `cellPiece A S s`: `A` clipped by the bisectors of `s` against every site,
  with Clip.lean's exact half-plane clipping. Its hull is `K ∩ cell(s)`
  (`convexHull_cellPiece`).
* `coverRadSqQ A S`: the largest squared distance from a generator of a
  piece to its site.
* **Covering** (`covers_coverRadSqQ`): every point of `K` is within
  `coverRadSqQ A S` of a site: it lies in the cell of a nearest site, hence in
  that cell's piece.
* **Exactness** (`exists_far_coverRadSqQ`, `not_covers_of_lt`): some point of
  `K` has every site at squared distance at least `coverRadSqQ A S`, so no
  smaller radius covers. `coverRadius_eq` states both with `dist` and
  `√R`.

Nothing assumes general position: sites may coincide, lie on the boundary or
outside `K`, and cocircular configurations are allowed. The generating sets
are not reduced to vertices, so the computation is quadratic per clip.
-/

namespace ComputationalGeometry

open Set Point2D

/-! ## The general principle -/

/-- The sites `S` cover `K` at squared radius `R`. -/
def CoversSq {ι : Type*} (S : ι → Point2D) (K : Set Point2D) (R : ℝ) : Prop :=
  ∀ p ∈ K, ∃ i, sqDist p (S i) ≤ R

theorem setOf_sqDist_le_eq (c : Point2D) {R : ℝ} (hR : 0 ≤ R) :
    {p | sqDist p c ≤ R} = Metric.closedBall c (Real.sqrt R) := by
  ext p
  simp only [mem_ofPred_eq, Metric.mem_closedBall, ← dist_sq_eq_sqDist]
  rw [Real.le_sqrt dist_nonneg hR]

theorem convex_sqDist_le (c : Point2D) (R : ℝ) : Convex ℝ {p | sqDist p c ≤ R} := by
  rcases lt_or_ge R 0 with hR | hR
  · have : {p | sqDist p c ≤ R} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hR (sqDist_nonneg p c)
    rw [this]; exact convex_empty
  · rw [setOf_sqDist_le_eq c hR]; exact convex_closedBall c _

/-- **Covering from pieces.** -/
theorem covers_of_pieces {ι κ : Type*} (S : ι → Point2D) (K : Set Point2D) (P : κ → Set Point2D)
    (a : κ → ι) (R : ℝ) (hK : K ⊆ ⋃ j, convexHull ℝ (P j))
    (hP : ∀ j, ∀ v ∈ P j, sqDist v (S (a j)) ≤ R) : CoversSq S K R := by
  intro p hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hK hp)
  exact ⟨a j, convexHull_min (fun v hv => hP j v hv) (convex_sqDist_le _ R) hj⟩

/-- **Exactness from cells**: a generator in `K` and in the cell of its site
whose squared distance to that site is `R` is at squared distance at least `R`
from every site. -/
theorem exact_of_cells {ι : Type*} (S : ι → Point2D) {v : Point2D} {i : ι} {R : ℝ}
    (hcell : ∀ t, sqDist v (S i) ≤ sqDist v (S t)) (hR : sqDist v (S i) = R) :
    ∀ t, R ≤ sqDist v (S t) := fun t => hR ▸ hcell t

/-- No radius below the distance from `v ∈ K` to its nearest site covers. -/
theorem not_coversSq_of_far {ι : Type*} {S : ι → Point2D} {K : Set Point2D} {v : Point2D}
    (hv : v ∈ K) {R R' : ℝ} (hfar : ∀ t, R ≤ sqDist v (S t)) (hlt : R' < R) :
    ¬ CoversSq S K R' := by
  intro h
  obtain ⟨t, ht⟩ := h v hv
  linarith [hfar t]

/-! ## Bisectors as rational half-planes -/

/-- Two points whose left half-plane is the set of points at least as close to
`s` as to `t`. -/
def bisectQ (s t : QPoint) : QPoint × QPoint :=
  (⟨(s.x + t.x) / 2, (s.y + t.y) / 2⟩,
    ⟨(s.x + t.x) / 2 - (t.y - s.y), (s.y + t.y) / 2 + (t.x - s.x)⟩)

theorem orient_bisectQ (s t : QPoint) (p : Point2D) :
    orient (bisectQ s t).1.toPoint2D (bisectQ s t).2.toPoint2D p =
      (sqDist p t.toPoint2D - sqDist p s.toPoint2D) / 2 := by
  simp only [orient_def, bisectQ, sqDist, QPoint.x_toPoint2D, QPoint.y_toPoint2D]
  push_cast
  ring

theorem mem_halfPlane_bisectQ (s t : QPoint) (p : Point2D) :
    0 ≤ orient (bisectQ s t).1.toPoint2D (bisectQ s t).2.toPoint2D p ↔
      sqDist p s.toPoint2D ≤ sqDist p t.toPoint2D := by
  rw [orient_bisectQ]
  constructor <;> intro h <;> linarith

/-! ## Cell pieces -/

/-- The generating set of `conv A ∩ cell(s)`. -/
def cellPiece (A S : List QPoint) (s : QPoint) : List QPoint :=
  clipManyQ A (S.map (bisectQ s))

/-- **The piece is the polygon cut by the Voronoi cell.** -/
theorem convexHull_cellPiece (A S : List QPoint) (s : QPoint) :
    convexHull ℝ (ptSetQ (cellPiece A S s)) =
      convexHull ℝ (ptSetQ A) ∩ {p | ∀ t ∈ S, sqDist p s.toPoint2D ≤ sqDist p t.toPoint2D} := by
  rw [cellPiece, convexHull_clipManyQ]
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact and_congr_right fun _ => forall₂_congr fun t _ => mem_halfPlane_bisectQ s t p

/-- The squared distances from the generators of each piece to its site. -/
def pieceDists (A S : List QPoint) : List ℚ :=
  S.flatMap fun s => (cellPiece A S s).map fun v => sqDistQ v s

/-- **The computed squared covering radius.** -/
def coverRadSqQ (A S : List QPoint) : ℚ := (pieceDists A S).foldr max 0

theorem le_foldr_max {l : List ℚ} {q : ℚ} (hq : q ∈ l) : q ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    rcases List.mem_cons.mp hq with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_mem {l : List ℚ} (hl : l ≠ []) (h0 : ∀ q ∈ l, 0 ≤ q) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hl' : l = []
    · subst hl'; left; simp [h0 a List.mem_cons_self]
    · have hm := ih hl' fun q hq => h0 q (List.mem_cons_of_mem _ hq)
      rcases le_total a (l.foldr max 0) with h | h
      · right; rw [max_eq_right h]; exact hm
      · left; rw [max_eq_left h]

theorem sqDistQ_nonneg (a b : QPoint) : 0 ≤ sqDistQ a b := by unfold sqDistQ; positivity

/-- A point has a nearest site among a nonempty list. -/
theorem exists_nearest (S : List QPoint) (hS : S ≠ []) (p : Point2D) :
    ∃ s ∈ S, ∀ t ∈ S, sqDist p s.toPoint2D ≤ sqDist p t.toPoint2D := by
  obtain ⟨s, hs, hmin⟩ := S.toFinset.exists_min_image (fun s => sqDist p s.toPoint2D)
    (by simpa using List.toFinset_nonempty_iff S |>.mpr hS)
  exact ⟨s, List.mem_toFinset.mp hs, fun t ht => hmin t (List.mem_toFinset.mpr ht)⟩

/-- Every point of the polygon lies in the piece of a nearest site. -/
theorem exists_piece (A S : List QPoint) (hS : S ≠ []) {p : Point2D}
    (hp : p ∈ convexHull ℝ (ptSetQ A)) :
    ∃ s ∈ S, p ∈ convexHull ℝ (ptSetQ (cellPiece A S s)) := by
  obtain ⟨s, hs, hmin⟩ := exists_nearest S hS p
  exact ⟨s, hs, by rw [convexHull_cellPiece]; exact ⟨hp, hmin⟩⟩

/-- **Covering at the computed radius.** -/
theorem covers_coverRadSqQ (A S : List QPoint) (hS : S ≠ []) {p : Point2D}
    (hp : p ∈ convexHull ℝ (ptSetQ A)) :
    ∃ s ∈ S, sqDist p s.toPoint2D ≤ coverRadSqQ A S := by
  obtain ⟨s, hs, hps⟩ := exists_piece A S hS hp
  refine ⟨s, hs, convexHull_min (fun v hv => ?_) (convex_sqDist_le _ _) hps⟩
  obtain ⟨w, hw, rfl⟩ := hv
  simp only [mem_ofPred_eq, sqDist_toPoint2D_Q]
  exact_mod_cast le_foldr_max (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)

/-- **The computed radius is attained**: some point of the polygon has every
site at squared distance at least `coverRadSqQ A S`. -/
theorem exists_far_coverRadSqQ (A S : List QPoint) (hA : A ≠ []) (hS : S ≠ []) :
    ∃ p ∈ convexHull ℝ (ptSetQ A), ∀ t ∈ S, (coverRadSqQ A S : ℝ) ≤ sqDist p t.toPoint2D := by
  -- the list of distances is nonempty: a point of `A` lies in some piece
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hA
  have haK : a.toPoint2D ∈ convexHull ℝ (ptSetQ A) := subset_convexHull ℝ _ ⟨a, ha, rfl⟩
  obtain ⟨s₀, hs₀, hp₀⟩ := exists_piece A S hS haK
  have hne : pieceDists A S ≠ [] := by
    intro h
    have : cellPiece A S s₀ = [] := by
      have := List.flatMap_eq_nil_iff.mp h s₀ hs₀
      simpa using this
    rw [this] at hp₀
    simp [ptSetQ] at hp₀
  have hmem := foldr_max_mem hne fun q hq => by
    obtain ⟨s, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
    exact sqDistQ_nonneg v s
  obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hmem
  obtain ⟨v, hv, hvq⟩ := List.mem_map.mp hq
  have hvK : v.toPoint2D ∈ convexHull ℝ (ptSetQ (cellPiece A S s)) :=
    subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  rw [convexHull_cellPiece] at hvK
  refine ⟨v.toPoint2D, hvK.1, fun t ht => ?_⟩
  have h1 : (coverRadSqQ A S : ℝ) = sqDist v.toPoint2D s.toPoint2D := by
    rw [sqDist_toPoint2D_Q, coverRadSqQ, ← hvq]
  rw [h1]
  exact hvK.2 t ht

/-- **No smaller radius covers.** -/
theorem not_covers_of_lt (A S : List QPoint) (hA : A ≠ []) (hS : S ≠ []) {R : ℝ}
    (hR : R < coverRadSqQ A S) :
    ¬ ∀ p ∈ convexHull ℝ (ptSetQ A), ∃ s ∈ S, sqDist p s.toPoint2D ≤ R := by
  intro h
  obtain ⟨p, hp, hfar⟩ := exists_far_coverRadSqQ A S hA hS
  obtain ⟨s, hs, hle⟩ := h p hp
  linarith [hfar s hs]

/-- **The covering radius of a convex polygon, exactly**: with
`r = √(coverRadSqQ A S)`, every point of `K = conv A` is within `r` of a site,
and some point of `K` is at distance at least `r` from every site. -/
theorem coverRadius_eq (A S : List QPoint) (hA : A ≠ []) (hS : S ≠ []) :
    (∀ p ∈ convexHull ℝ (ptSetQ A), ∃ s ∈ S,
        dist p s.toPoint2D ≤ Real.sqrt (coverRadSqQ A S)) ∧
      ∃ p ∈ convexHull ℝ (ptSetQ A), ∀ s ∈ S,
        Real.sqrt (coverRadSqQ A S) ≤ dist p s.toPoint2D := by
  constructor
  · intro p hp
    obtain ⟨s, hs, h⟩ := covers_coverRadSqQ A S hS hp
    refine ⟨s, hs, Real.le_sqrt_of_sq_le ?_⟩
    rw [dist_sq_eq_sqDist]; exact h
  · obtain ⟨p, hp, h⟩ := exists_far_coverRadSqQ A S hA hS
    refine ⟨p, hp, fun s hs => ?_⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_sqDist]
    exact Real.sqrt_le_sqrt (h s hs)

end ComputationalGeometry
