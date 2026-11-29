import LeanComputationalGeometry.Space3D.Volume
import LeanComputationalGeometry.Space3D.Decomposition

/-!
# Volume certificates for decompositions: covering plus volume sum gives disjoint interiors

* **Volume sum certifies non-overlap** (`measure_inter_eq_zero_of_sum_eq`): if
  finitely many measurable pieces cover a set of finite measure and their
  measures add up to the measure of the union, any two distinct pieces meet in
  a null set. A decomposition checker can therefore verify a covering and a
  volume sum (both exact computations) instead of pairwise interior
  disjointness.
* Each tetrahedron of integer coordinates has volume `|orient3dI| / 6`
  (`ITetra.volume_toSet`), and the six Kuhn tetrahedra have volume `1/6` each
  (`volume_kuhn`).
* The unit cube has volume `1` (`volume_unitCube`).
* **The Kuhn split is a decomposition up to null sets** (`kuhn_aedisjoint`):
  distinct Kuhn tetrahedra meet in a set of volume zero. With
  `cube_eq_iUnion_kuhn` this completes the certificate.
-/

namespace ComputationalGeometry

open Set MeasureTheory Point3D

/-- **Covering plus volume sum certifies null pairwise intersections.** -/
theorem measure_inter_eq_zero_of_sum_eq {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    [DecidableEq ι] {s : Finset ι} {A : ι → Set α} (hA : ∀ k ∈ s, MeasurableSet (A k))
    (hsum : μ (⋃ k ∈ s, A k) = ∑ k ∈ s, μ (A k)) (hfin : ∑ k ∈ s, μ (A k) ≠ ⊤)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : μ (A i ∩ A j) = 0 := by
  set t := (s.erase i).erase j
  have hjt : j ∉ t := by simp [t]
  have hit : i ∉ insert j t := by simp [t, hij]
  have hs : s = insert i (insert j t) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hj⟩), Finset.insert_erase hi]
  have hsum' : ∑ k ∈ s, μ (A k) = μ (A i) + μ (A j) + ∑ k ∈ t, μ (A k) := by
    rw [hs, Finset.sum_insert hit, Finset.sum_insert hjt, add_assoc]
  have hU : μ (⋃ k ∈ s, A k) ≤ μ (A i ∪ A j) + ∑ k ∈ t, μ (A k) := by
    have : (⋃ k ∈ s, A k) = (A i ∪ A j) ∪ ⋃ k ∈ t, A k := by
      rw [hs]; simp only [Finset.set_biUnion_insert, Set.union_assoc]
    rw [this]
    exact (measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le _ _) _)
  have hui := measure_union_add_inter (μ := μ) (A i) (hA j hj)
  have key : ∑ k ∈ s, μ (A k) + μ (A i ∩ A j) ≤ ∑ k ∈ s, μ (A k) + 0 := by
    calc ∑ k ∈ s, μ (A k) + μ (A i ∩ A j)
        ≤ μ (A i ∪ A j) + ∑ k ∈ t, μ (A k) + μ (A i ∩ A j) := by
          rw [← hsum]; exact add_le_add_left hU _
      _ = μ (A i) + μ (A j) + ∑ k ∈ t, μ (A k) := by rw [add_right_comm, hui]
      _ = ∑ k ∈ s, μ (A k) + 0 := by rw [hsum', add_zero]
  exact le_antisymm (ENNReal.le_of_add_le_add_left hfin key) bot_le

/-- The volume of an integer tetrahedron. -/
theorem ITetra.volume_toSet (T : ITetra) :
    volume T.toSet = ENNReal.ofReal (|(T.orient : ℝ)| / 6) := by
  rw [ITetra.toSet, volume_tetrahedron, orient3d_toPoint3D, ITetra.orient]

theorem ITetra.measurableSet_toSet (T : ITetra) : MeasurableSet T.toSet := by
  rw [ITetra.toSet]
  exact ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet

/-- **Each Kuhn tetrahedron has volume `1/6`.** -/
theorem volume_kuhn {T : ITetra} (hT : T ∈ kuhn) : volume T.toSet = 6⁻¹ := by
  rw [T.volume_toSet, kuhn_orient3dI T hT]
  norm_num [ENNReal.ofReal_div_of_pos]

/-- **The unit cube has volume `1`.** -/
theorem volume_unitCube : volume unitCube = 1 := by
  have : unitCube = WithLp.ofLp ⁻¹' cubeV := by
    ext p
    simp only [unitCube, cubeV, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
      IsEmpty.forall_iff, Pi.zero_apply, Pi.one_apply, Point3D.x, Point3D.y, Point3D.z]
    tauto
  rw [this, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (show MeasurableSet cubeV from measurableSet_Icc).nullMeasurableSet,
    volume_cubeV]

/-- **Distinct Kuhn tetrahedra meet in a null set.** -/
theorem kuhn_aedisjoint {i j : Fin kuhn.length} (hij : i ≠ j) :
    volume ((kuhn.get i).toSet ∩ (kuhn.get j).toSet) = 0 := by
  have hcov : (⋃ k ∈ (Finset.univ : Finset (Fin kuhn.length)), (kuhn.get k).toSet) = unitCube := by
    rw [cube_eq_iUnion_kuhn]
    ext p
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨kuhn.get k, List.get_mem _ _, hk⟩
    · rintro ⟨T, hT, hp⟩
      obtain ⟨k, rfl⟩ := List.get_of_mem hT
      exact ⟨k, hp⟩
  have hvol : ∑ k : Fin kuhn.length, volume (kuhn.get k).toSet = 1 := by
    rw [Finset.sum_congr rfl fun k _ => volume_kuhn (List.get_mem _ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show kuhn.length = 6 from rfl]
    norm_num [ENNReal.mul_inv_cancel]
  refine measure_inter_eq_zero_of_sum_eq volume (fun k _ => (kuhn.get k).measurableSet_toSet) ?_ ?_
    (Finset.mem_univ i) (Finset.mem_univ j) hij
  · rw [hcov, volume_unitCube, hvol]
  · rw [hvol]; exact ENNReal.one_ne_top

end ComputationalGeometry
