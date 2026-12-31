import LeanComputationalGeometry.BufferArc
import LeanComputationalGeometry.Polygon.Holes
import LeanComputationalGeometry.Polygon.WindingTopology

/-!
# Polygons are bounded

* `RawPolygon.windingNumber_eq_zero_of_left`: the winding number vanishes to the left of every vertex. The
  other three sides are in `Polygon/Winding.lean`.
* `RawPolygon.isBounded_region`, `RegionExpr.isBounded_domain`: so the region of any ring is bounded, and with
  it every union of polygons with holes. Only a complement can be unbounded.
-/

namespace ComputationalGeometry

open Point2D Set

theorem edgeContribution_of_left {p a b : Point2D} (ha : p.x < a.x) (hb : p.x < b.x) :
    edgeContribution p a b = atOrBelow p a - atOrBelow p b := by
  have key : orient a b p = (b.x - p.x) * (p.y - a.y) + (a.x - p.x) * (b.y - p.y) := by
    simp only [orient_def]; ring
  rcases le_or_gt a.y p.y with h1 | h1 <;> rcases le_or_gt b.y p.y with h2 | h2
  · rw [edgeContribution_of_below h1 h2]; simp [atOrBelow, h1, h2]
  · rw [edgeContribution_of_up h1 h2, ite_eq_left]
    · simp [atOrBelow, h1, not_le.mpr h2]
    · rw [key]; nlinarith [mul_nonneg (sub_pos.mpr hb).le (sub_nonneg.mpr h1),
        mul_pos (sub_pos.mpr ha) (sub_pos.mpr h2)]
  · rw [edgeContribution_of_down h1 h2, ite_eq_left]
    · simp [atOrBelow, not_le.mpr h1, h2]
    · rw [key]; nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr h1),
        mul_nonneg (sub_pos.mpr ha).le (sub_nonneg.mpr h2)]
  · rw [edgeContribution_of_above h1 h2]; simp [atOrBelow, not_le.mpr h1, not_le.mpr h2]

namespace RawPolygon

variable (P : RawPolygon)

/-- It vanishes to the left of every vertex. -/
theorem windingNumber_eq_zero_of_left {p : Point2D} (h : ∀ i, p.x < (P.vertex i).x) :
    P.windingNumber p = 0 := by
  have e : P.windingNumber p = ∑ i, (atOrBelow p (P.vertex i) - atOrBelow p (P.vertex (P.next i))) :=
    Finset.sum_congr rfl fun i _ => edgeContribution_of_left (h i) (h _)
  rw [e, Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (finRotate P.n) fun i => atOrBelow p (P.vertex i)).symm

/-- **The region of a ring is bounded.** -/
theorem isBounded_region : Bornology.IsBounded P.region := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, |(P.vertex i).x| ≤ M ∧ |(P.vertex i).y| ≤ M :=
    ⟨∑ i, (|(P.vertex i).x| + |(P.vertex i).y|), fun i => by
      have := Finset.single_le_sum (f := fun i => |(P.vertex i).x| + |(P.vertex i).y|)
        (fun _ _ => by positivity) (Finset.mem_univ i)
      constructor <;> linarith [abs_nonneg (P.vertex i).x, abs_nonneg (P.vertex i).y]⟩
  have hbox : ∀ p ∈ P.region, |p.x| ≤ M ∧ |p.y| ≤ M := by
    rintro p (⟨i, hi⟩ | hw)
    · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hi
      obtain rfl : s = 1 - t := by linarith
      obtain ⟨a1, a2⟩ := hM i
      obtain ⟨b1, b2⟩ := hM (P.next i)
      rw [abs_le] at a1 a2 b1 b2
      simp only [x_add, y_add, x_smul, y_smul, edge, abs_le] at *
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · by_contra hn
      refine hw ?_
      rw [not_and_or, not_le, not_le, lt_abs, lt_abs] at hn
      rcases hn with (hn | hn) | (hn | hn)
      · exact P.windingNumber_eq_zero_of_right fun i => (abs_le.mp (hM i).1).2.trans_lt hn
      · exact P.windingNumber_eq_zero_of_left fun i => by linarith [(abs_le.mp (hM i).1).1]
      · exact P.windingNumber_eq_zero_of_above fun i => (abs_le.mp (hM i).2).2.trans hn.le
      · exact P.windingNumber_eq_zero_of_below fun i => by linarith [(abs_le.mp (hM i).2).1]
  refine (Metric.isBounded_closedBall (x := (0 : Point2D)) (r := M + M)).subset fun p hp => ?_
  obtain ⟨h1, h2⟩ := hbox p hp
  rw [Metric.mem_closedBall, dist_zero_eq, Real.sqrt_le_left (by linarith [abs_nonneg p.x])]
  have := sq_le_sq' (by linarith [abs_nonneg p.x]) h1
  have := sq_le_sq' (by linarith [abs_nonneg p.y]) h2
  rw [sq_abs] at *
  nlinarith [mul_nonneg ((abs_nonneg p.x).trans h1) ((abs_nonneg p.x).trans h1)]

end RawPolygon

namespace RegionExpr

/-- A finite union of polygons with holes is bounded. -/
theorem isBounded_domain (D : IDomain) : Bornology.IsBounded (RegionExpr.domain D).toSet := by
  have h : ∀ D : PolygonalDomain, Bornology.IsBounded (PolygonalDomain.region D) := fun D => by
    induction D with
    | nil => simp [PolygonalDomain.region]
    | cons P D ih =>
      have e : PolygonalDomain.region (P :: D) = P.region ∪ PolygonalDomain.region D := by
        ext p; simp [PolygonalDomain.region]
      rw [e]
      exact (P.outer.isBounded_region.subset sdiff_subset).union ih
  exact h _

variable {e f : RegionExpr}

theorem isBounded_union (he : Bornology.IsBounded e.toSet) (hf : Bornology.IsBounded f.toSet) :
    Bornology.IsBounded (e.union f).toSet := he.union hf

theorem isBounded_inter (he : Bornology.IsBounded e.toSet) : Bornology.IsBounded (e.inter f).toSet :=
  he.subset inter_subset_left

theorem isBounded_diff (he : Bornology.IsBounded e.toSet) : Bornology.IsBounded (e.diff f).toSet :=
  he.subset sdiff_subset

end RegionExpr

end ComputationalGeometry
