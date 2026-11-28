import LeanComputationalGeometry.ExactVoronoi
import LeanComputationalGeometry.MonotoneChain.Cost
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The diameter of a point set

* `farthestPairI S`: a pair of entries of `S` at two positions, at least as far apart as every
  such pair (`farthestPairI_sound`), by brute force over all pairs, comparing squared distances;
* `diam_ptSet_eq`: its distance is Mathlib's `Metric.diam` of the point set; a set with fewer
  than two points has diameter `0`;
* `diam_ptSet_monotoneChainI`: the convex hull computed by the monotone chain has the same
  diameter as the input (Mathlib's `convexHull_diam` and `monotoneChainI_correct`), so
  `diameterViaHullI S = farthestPairI (monotoneChainI S)` also gives the diameter
  (`diameterViaHullI_sound`), with the brute force run on the hull's `h` vertices only.

Cost: `farthestPairI` compares `n (n - 1) / 2` pairs; `diameterViaHullI` costs the monotone chain
(`monotoneChainCost_le`) plus `h (h - 1) / 2` pairs. Rotating calipers, which would bring the
second part to `O(h)`, is not formalised yet.
-/

namespace ComputationalGeometry

/-- A farthest pair of entries at two different positions. -/
def farthestPairI (S : List IPoint) : Option (IPoint × IPoint) :=
  argminI (fun pq => -sqDistI pq.1 pq.2) (allPairs S)

theorem farthestPairI_sound {S : List IPoint} {a b : IPoint}
    (h : farthestPairI S = some (a, b)) :
    List.Sublist [a, b] S ∧ ∀ c d, List.Sublist [c, d] S →
      dist c.toPoint2D d.toPoint2D ≤ dist a.toPoint2D b.toPoint2D := by
  obtain ⟨hab, hmax⟩ := argminI_spec _ _ h
  refine ⟨(mem_allPairs_iff S).mp hab, fun c d hcd => ?_⟩
  have := hmax (c, d) ((mem_allPairs_iff S).mpr hcd)
  exact (dist_le_dist_iff_sqDistI _ _ _ _).mpr (by simp only at this; omega)

theorem farthestPairI_eq_none_iff (S : List IPoint) : farthestPairI S = none ↔ S.length < 2 := by
  rw [farthestPairI, argminI_eq_none_iff]
  match S with
  | [] => simp [allPairs]
  | [a] => simp [allPairs]
  | a :: b :: rest => simp [allPairs]

/-- Two different entries of a list sit at two positions, in one order or the other. -/
theorem sublist_pair_of_mem {s t : IPoint} (hst : s ≠ t) :
    ∀ {S : List IPoint}, s ∈ S → t ∈ S → List.Sublist [s, t] S ∨ List.Sublist [t, s] S
  | [], hs, _ => absurd hs (List.not_mem_nil)
  | x :: xs, hs, ht => by
    rcases List.mem_cons.mp hs with rfl | hs'
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact absurd rfl hst
      · exact Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr ht'))
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact Or.inr (List.Sublist.cons_cons _ (List.singleton_sublist.mpr hs'))
      · rcases sublist_pair_of_mem hst hs' ht' with h | h
        · exact Or.inl (h.cons _)
        · exact Or.inr (h.cons _)

theorem isBounded_ptSet (S : List IPoint) : Bornology.IsBounded (ptSet S) := by
  have : ptSet S = (fun s : IPoint => s.toPoint2D) '' {s | s ∈ S} := by
    ext p; simp [ptSet]
  rw [this]
  exact ((List.finite_toSet S).image _).isBounded

/-- **The diameter.** The farthest pair realises Mathlib's diameter of the point set. -/
theorem diam_ptSet_eq {S : List IPoint} {a b : IPoint} (h : farthestPairI S = some (a, b)) :
    Metric.diam (ptSet S) = dist a.toPoint2D b.toPoint2D := by
  obtain ⟨hab, hmax⟩ := farthestPairI_sound h
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le dist_nonneg
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    by_cases hst : s = t
    · subst hst; simp
    · rcases sublist_pair_of_mem hst hs ht with h' | h'
      · exact hmax s t h'
      · rw [dist_comm]; exact hmax t s h'
  · exact Metric.dist_le_diam_of_mem (isBounded_ptSet S)
      ⟨a, hab.subset (by simp), rfl⟩ ⟨b, hab.subset (by simp), rfl⟩

/-- Fewer than two points: diameter `0`. -/
theorem diam_ptSet_eq_zero {S : List IPoint} (h : farthestPairI S = none) :
    Metric.diam (ptSet S) = 0 := by
  rw [farthestPairI_eq_none_iff] at h
  match S, h with
  | [], _ => simp [ptSet]
  | [a], _ =>
    have : ptSet [a] = {a.toPoint2D} := by ext p; simp [ptSet, eq_comm]
    rw [this, Metric.diam_singleton]

/-- The monotone chain's hull has the input's diameter. -/
theorem diam_ptSet_monotoneChainI (S : List IPoint) :
    Metric.diam (ptSet (monotoneChainI S)) = Metric.diam (ptSet S) := by
  rw [← convexHull_diam, (monotoneChainI_correct S).2, convexHull_diam]

/-- The diameter computed on the hull's vertices only. -/
def diameterViaHullI (S : List IPoint) : Option (IPoint × IPoint) := farthestPairI (monotoneChainI S)

theorem diameterViaHullI_sound {S : List IPoint} {a b : IPoint}
    (h : diameterViaHullI S = some (a, b)) :
    a ∈ S ∧ b ∈ S ∧ Metric.diam (ptSet S) = dist a.toPoint2D b.toPoint2D := by
  have hd := diam_ptSet_eq h
  rw [diam_ptSet_monotoneChainI] at hd
  obtain ⟨hab, -⟩ := farthestPairI_sound h
  exact ⟨(monotoneChainI_correct S).1 a (hab.subset (by simp)),
    (monotoneChainI_correct S).1 b (hab.subset (by simp)), hd⟩

end ComputationalGeometry
