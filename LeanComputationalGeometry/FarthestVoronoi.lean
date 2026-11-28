import LeanComputationalGeometry.ExactVoronoi
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Farthest-point Voronoi cells

The farthest-point Voronoi cell of a site `s` among the sites `S` is the set of points at least as
far from `s` as from every site (`farCell`).

* `mem_farCell_iff_halfPlanes`: it is the intersection of the closed half-planes on the far side
  of the perpendicular bisectors, so it is convex (`convex_farCell`) and closed
  (`isClosed_farCell`);
* `farCell_tie_of_mem_convexHull`: a site in the convex hull of other sites `T` has, at every
  point of its farthest cell, a site of `T` exactly as far: only sites on the boundary of the
  hull can own a farthest cell alone (the maximum principle for the convex function `dist p`,
  Mathlib's `ConvexOn.exists_ge_of_mem_convexHull`);
* `farthestI q S`: a farthest site from `q`, by brute force (`farthestI_sound`): `q` lies in its
  farthest cell.

The farthest-point Voronoi diagram as a subdivision (a tree of unbounded cells, one per hull
vertex) is not formalised.
-/

namespace ComputationalGeometry

open Point2D

/-- The farthest-point Voronoi cell of `s` among the sites `S`. -/
def farCell (S : Set Point2D) (s : Point2D) : Set Point2D := {p | ∀ t ∈ S, dist p t ≤ dist p s}

theorem mem_farCell_iff_halfPlanes {S : Set Point2D} {s p : Point2D} :
    p ∈ farCell S s ↔ ∀ t ∈ S, sqDist t 0 - sqDist s 0 ≤ 2 * dot p (t - s) := by
  simp only [farCell, Set.mem_ofPred_eq, dist_le_dist_iff_sqDist]
  refine forall₂_congr fun t _ => ?_
  simp only [sqDist, dot, x_sub, y_sub, x_zero, y_zero]
  constructor <;> intro h <;> nlinarith

theorem convex_farCell (S : Set Point2D) (s : Point2D) : Convex ℝ (farCell S s) := by
  intro x hx y hy α β hα hβ hαβ
  rw [mem_farCell_iff_halfPlanes] at hx hy ⊢
  intro t ht
  have h1 := hx t ht
  have h2 := hy t ht
  have hd : dot (α • x + β • y) (t - s) = α * dot x (t - s) + β * dot y (t - s) := by
    simp only [dot, x_add, y_add, x_smul, y_smul]; ring
  rw [hd]
  have e : (α + β) * (sqDist t 0 - sqDist s 0) = sqDist t 0 - sqDist s 0 := by rw [hαβ, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]

theorem isClosed_farCell (S : Set Point2D) (s : Point2D) : IsClosed (farCell S s) := by
  have : farCell S s = ⋂ t ∈ S, {p | dist p t ≤ dist p s} := by ext p; simp [farCell]
  rw [this]
  exact isClosed_biInter fun t _ => isClosed_le (by fun_prop) (by fun_prop)

/-- **Sites inside the hull tie.** If `s` lies in the convex hull of sites `T ⊆ S`, then at every
point of its farthest cell some site of `T` is exactly as far as `s`. -/
theorem farCell_tie_of_mem_convexHull {S T : Set Point2D} {s p : Point2D} (hTS : T ⊆ S)
    (hs : s ∈ convexHull ℝ T) (hp : p ∈ farCell S s) : ∃ t ∈ T, dist p t = dist p s := by
  have hconv : ConvexOn ℝ Set.univ (fun x : Point2D => dist p x) :=
    (convexOn_dist p convex_univ).congr fun x _ => dist_comm x p
  obtain ⟨t, ht, hle⟩ := hconv.exists_ge_of_mem_convexHull (Set.subset_univ _) hs
  exact ⟨t, ht, le_antisymm (hp t (hTS ht)) hle⟩

/-- A farthest site from `q`. -/
def farthestI (q : IPoint) (S : List IPoint) : Option IPoint := argminI (fun s => -sqDistI q s) S

theorem farthestI_sound {q r : IPoint} {S : List IPoint} (h : farthestI q S = some r) :
    r ∈ S ∧ q.toPoint2D ∈ farCell (ptSet S) r.toPoint2D := by
  obtain ⟨hr, hmax⟩ := argminI_spec _ S h
  refine ⟨hr, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have := hmax t ht
  exact (dist_le_dist_iff_sqDistI _ _ _ _).mpr (by omega)

end ComputationalGeometry
