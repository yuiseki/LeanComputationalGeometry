import LeanComputationalGeometry.Extremal.Packing.Oler
import LeanComputationalGeometry.Extremal.Packing.SimplicialComplex

/-! # Oler estimates for finite planar simplicial complexes -/

namespace ComputationalGeometry

open MeasureTheory

namespace PlanarSimplicialComplex

variable {n : ℕ} {x : Fin n → Point2D} (K : PlanarSimplicialComplex x)

/-- The longest-edge induction has precisely the three incidence cases used
by Folkman--Graham: no incident triangle, one incident triangle, or two. -/
theorem exists_longest_edge_incidence_cases
    (hne : K.edges.Nonempty) :
    ∃ e ∈ K.edges,
      (∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) ∧
      ((K.incidentTriangles e).card = 0 ∨
        (K.incidentTriangles e).card = 1 ∨
        (K.incidentTriangles e).card = 2) := by
  obtain ⟨e, he, hmax⟩ := K.exists_longest_edge hne
  have hcard := K.incidentTriangles_card_le_two (K.card_eq_two_of_mem_edges he)
  have hcases : (K.incidentTriangles e).card = 0 ∨
      (K.incidentTriangles e).card = 1 ∨
      (K.incidentTriangles e).card = 2 := by omega
  exact ⟨e, he, hmax, hcases⟩

/-- In the zero-incidence case the longest edge is an isolated one-dimensional
face, so its deletion decreases the Oler functional for unit-separated edges. -/
theorem olerFunctional_deleteLongestEdge_of_zero_incidence
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hzero : (K.incidentTriangles e).card = 0)
    (hlen : 1 ≤ edgeLength (x := x) e) :
    ∃ hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t,
      (K.deleteIsolatedEdge e he hfree).olerFunctional ≤ K.olerFunctional := by
  have hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t := by
    intro t ht het
    have hmem : t ∈ K.incidentTriangles e :=
      K.mem_incidentTriangles_iff.mpr ⟨ht, het⟩
    have hpos : 0 < (K.incidentTriangles e).card :=
      Finset.card_pos.mpr ⟨t, hmem⟩
    omega
  refine ⟨hfree, ?_⟩
  exact K.olerFunctional_deleteIsolatedEdge e he hfree hlen

/-- A triangle incident to a longest edge satisfies the local Oler estimate
when all edges have length at least one. The perimeter correction is the sum
of the other two side lengths, and the face measure is its Euclidean area. -/
theorem boundaryTriangle_localEstimate_of_longestEdge
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t})
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) :
    4 / Real.sqrt 3 * (volume (simplexHull x t)).toReal + edgeLength (x := x) e ≥
      ∑ f ∈ K.edges.erase e,
        (if f ⊆ t then edgeLength (x := x) f else 0) := by
  obtain ⟨a, b, c, heq, hteq, hab, hac, hbc, hcor⟩ :=
    K.perimeterCorrection_eq_outerSideLengths e t he ht hinc
  have htriangle : ({a, b, c} : Finset (Fin n)) ∈ K.triangles := by
    rw [← hteq]
    exact ht
  have hacard : ({a, c} : Finset (Fin n)).card = 2 := by simp [hac]
  have hbcCard : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbc]
  have hacEdge : ({a, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htriangle (by simp) hacard
  have hbcEdge : ({b, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htriangle (by simp) hbcCard
  have hlenAC := hlen {a, c} hacEdge
  have hlenBC := hlen {b, c} hbcEdge
  have hmaxAC := hmax {a, c} hacEdge
  have hmaxBC := hmax {b, c} hbcEdge
  rw [edgeLength_pair_eq_dist hac, heq, edgeLength_pair_eq_dist hab] at hmaxAC
  rw [edgeLength_pair_eq_dist hbc, heq, edgeLength_pair_eq_dist hab] at hmaxBC
  rw [edgeLength_pair_eq_dist hac] at hlenAC
  rw [edgeLength_pair_eq_dist hbc] at hlenBC
  have hlenCA : 1 ≤ dist (x c) (x a) := by simpa [dist_comm] using hlenAC
  have hlenCB : 1 ≤ dist (x c) (x b) := by simpa [dist_comm] using hlenBC
  have hbase : edgeLength (x := x) e = dist (x a) (x b) := by
    rw [heq, edgeLength_pair_eq_dist hab]
  have harea : (volume (simplexHull x t)).toReal =
      |orient (x a) (x b) (x c)| / 2 := by
    rw [hteq, volume_simplexHull_triple (x := x)]
    exact ENNReal.toReal_ofReal (by positivity)
  rcases le_total (dist (x a) (x c)) (dist (x b) (x c)) with hcompare | hcompare
  · have hlocal := oler_triangle_inequality_of_points hlenCA
      (by simpa [dist_comm] using hcompare) hmaxBC
    calc
      4 / Real.sqrt 3 * (volume (simplexHull x t)).toReal + edgeLength (x := x) e
          = 4 / Real.sqrt 3 * (|orient (x a) (x b) (x c)| / 2) +
              dist (x a) (x b) := by rw [harea, hbase]
      _ ≥ dist (x b) (x c) + dist (x c) (x a) := hlocal
      _ = ∑ f ∈ K.edges.erase e,
            (if f ⊆ t then edgeLength (x := x) f else 0) := by
          rw [hcor, dist_comm (x c) (x a)]
          ring
  · have hlocal := oler_triangle_inequality_of_points hlenCB
      (by simpa [dist_comm] using hcompare)
      (by simpa [dist_comm] using hmaxAC)
    have horient : |orient (x b) (x a) (x c)| =
        |orient (x a) (x b) (x c)| := by
      rw [orient_swap₁₂, abs_neg]
    rw [horient, dist_comm (x b) (x a), dist_comm (x c) (x b)] at hlocal
    calc
      4 / Real.sqrt 3 * (volume (simplexHull x t)).toReal + edgeLength (x := x) e
          = 4 / Real.sqrt 3 * (|orient (x a) (x b) (x c)| / 2) +
              dist (x a) (x b) := by rw [harea, hbase]
      _ ≥ dist (x b) (x c) + dist (x a) (x c) := by linarith
      _ = ∑ f ∈ K.edges.erase e,
            (if f ⊆ t then edgeLength (x := x) f else 0) := by rw [hcor]; ring

/-- A longest edge incident to exactly one triangle can be deleted without
increasing the Oler functional, when all edges are 1-separated. -/
theorem olerFunctional_deleteBoundaryTriangle_of_longestEdge
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t})
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) :
    (K.deleteBoundaryTriangle e t he ht hinc).olerFunctional ≤ K.olerFunctional :=
  K.olerFunctional_deleteBoundaryTriangle_of_local e t he ht hinc
    (K.boundaryTriangle_localEstimate_of_longestEdge e t he ht hinc hlen hmax)

end PlanarSimplicialComplex

end ComputationalGeometry
