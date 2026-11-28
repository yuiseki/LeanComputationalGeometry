import LeanComputationalGeometry.Space3D.Tetrahedron

/-!
# A tetrahedral decomposition certificate: the Kuhn (Freudenthal) split of the cube

The unit cube `[0, 1]³` is split into the six tetrahedra `0, e_i, e_i + e_j, (1, 1, 1)`, one for
each ordering `p_i ≥ p_j ≥ p_k` of the coordinates (`kuhn`). Proved here:

* each of the six integer tetrahedra is positively oriented with `orient3dI = 1`, i.e. signed
  volume `1/6`, so their signed volumes sum to `1`, the volume of the cube (`kuhn_orient3dI`,
  `kuhn_sum_orient3dI`);
* the union of their closed convex hulls is exactly the closed unit cube (`cube_eq_iUnion_kuhn`).

Not proved: that the interiors of the six tetrahedra are pairwise disjoint (only the covering and
the volume count are certified), and that `orient3d / 6` is the Lebesgue measure.
-/

namespace ComputationalGeometry

open Set Point3D

/-- A tetrahedron with integer vertices. -/
structure ITetra where
  a : IPoint3
  b : IPoint3
  c : IPoint3
  d : IPoint3
  deriving DecidableEq, Repr

/-- The closed tetrahedron, as Mathlib's convex hull. -/
noncomputable def ITetra.toSet (T : ITetra) : Set Point3D :=
  convexHull ℝ {T.a.toPoint3D, T.b.toPoint3D, T.c.toPoint3D, T.d.toPoint3D}

/-- The integer orientation of a tetrahedron. -/
def ITetra.orient (T : ITetra) : ℤ := orient3dI T.a T.b T.c T.d

/-- The six Kuhn tetrahedra of the unit cube, ordered so that each is positively oriented. -/
def kuhn : List ITetra :=
  [ ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩⟩,   -- x ≥ y ≥ z
    ⟨⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩⟩,   -- y ≥ z ≥ x
    ⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩⟩,   -- z ≥ x ≥ y
    ⟨⟨0, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 1⟩⟩,   -- x ≥ z ≥ y
    ⟨⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 1⟩⟩,   -- y ≥ x ≥ z
    ⟨⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩⟩ ]  -- z ≥ y ≥ x

/-- Each Kuhn tetrahedron has orientation `1` (signed volume `1/6`). -/
theorem kuhn_orient3dI : ∀ T ∈ kuhn, T.orient = 1 := by decide

/-- The signed volumes `orient3dI / 6` of the six tetrahedra sum to the cube's volume `1`. -/
theorem kuhn_sum_orient3dI : (kuhn.map ITetra.orient).sum = 6 := by decide

/-- The closed unit cube. -/
def unitCube : Set Point3D :=
  {p | 0 ≤ p.x ∧ p.x ≤ 1 ∧ 0 ≤ p.y ∧ p.y ≤ 1 ∧ 0 ≤ p.z ∧ p.z ≤ 1}

theorem convex_unitCube : Convex ℝ unitCube := by
  intro p hp q hq α β hα hβ hαβ
  simp only [unitCube, mem_ofPred_eq, x_add, y_add, z_add, x_smul, y_smul, z_smul] at hp hq ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hq
  refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_⟩ <;> nlinarith

private theorem pos_of_mem {T : ITetra} (hT : T ∈ kuhn) :
    0 < orient3d T.a.toPoint3D T.b.toPoint3D T.c.toPoint3D T.d.toPoint3D := by
  rw [orient3d_toPoint3D]
  have := kuhn_orient3dI T hT
  unfold ITetra.orient at this
  rw [this]; norm_num

/-- **Certificate.** The closed unit cube is the union of the six Kuhn tetrahedra. -/
theorem cube_eq_iUnion_kuhn : unitCube = ⋃ T ∈ kuhn, T.toSet := by
  apply Subset.antisymm
  · intro p hp
    simp only [unitCube, mem_ofPred_eq] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    rw [mem_iUnion₂]
    have key : ∀ T ∈ kuhn, TetraContainsTest T.a.toPoint3D T.b.toPoint3D T.c.toPoint3D
        T.d.toPoint3D p → ∃ i, ∃ (_ : i ∈ kuhn), p ∈ i.toSet := fun T hT h =>
      ⟨T, hT, (mem_convexHull_iff_tetraContainsTest (pos_of_mem hT) p).mpr h⟩
    rcases le_total p.y p.x with hxy | hxy <;> rcases le_total p.z p.y with hyz | hyz <;>
      rcases le_total p.z p.x with hxz | hxz
    all_goals first
      | (refine key ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 1⟩⟩ (by decide) ?_
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
         simp only [orient3d_def, IPoint3.x_toPoint3D, IPoint3.y_toPoint3D,
           IPoint3.z_toPoint3D] <;> push_cast <;> nlinarith)
      | (refine key ⟨⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩⟩ (by decide) ?_
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
         simp only [orient3d_def, IPoint3.x_toPoint3D, IPoint3.y_toPoint3D,
           IPoint3.z_toPoint3D] <;> push_cast <;> nlinarith)
      | (refine key ⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩⟩ (by decide) ?_
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
         simp only [orient3d_def, IPoint3.x_toPoint3D, IPoint3.y_toPoint3D,
           IPoint3.z_toPoint3D] <;> push_cast <;> nlinarith)
      | (refine key ⟨⟨0, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 1⟩⟩ (by decide) ?_
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
         simp only [orient3d_def, IPoint3.x_toPoint3D, IPoint3.y_toPoint3D,
           IPoint3.z_toPoint3D] <;> push_cast <;> nlinarith)
      | (refine key ⟨⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 1⟩⟩ (by decide) ?_
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
         simp only [orient3d_def, IPoint3.x_toPoint3D, IPoint3.y_toPoint3D,
           IPoint3.z_toPoint3D] <;> push_cast <;> nlinarith)
      | (refine key ⟨⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩⟩ (by decide) ?_
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
         simp only [orient3d_def, IPoint3.x_toPoint3D, IPoint3.y_toPoint3D,
           IPoint3.z_toPoint3D] <;> push_cast <;> nlinarith)
  · refine iUnion₂_subset fun T hT => convexHull_min ?_ convex_unitCube
    simp only [kuhn, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [insert_subset_iff, singleton_subset_iff, unitCube, mem_ofPred_eq,
        IPoint3.x_toPoint3D, IPoint3.y_toPoint3D, IPoint3.z_toPoint3D]
      norm_num

end ComputationalGeometry
