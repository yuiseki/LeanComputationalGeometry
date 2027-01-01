import LeanComputationalGeometry.Sweep

/-!
# Example: two crossing segments are neighbours before they cross

`(0,0) (2,2)` and `(0,2) (2,0)` cross at `(1,1)`.
-/

namespace ComputationalGeometry.Examples

open Set Point2D Segment Sweep

/-- The rising segment. -/
noncomputable def rising : Segment := ⟨Point2D.mk 0 0, Point2D.mk 2 2⟩

/-- The falling segment. -/
noncomputable def falling : Segment := ⟨Point2D.mk 0 2, Point2D.mk 2 0⟩

theorem height_rising (x : ℝ) : rising.height x = x := by simp [height, rising]

theorem height_falling (x : ℝ) : falling.height x = 2 - x := by simp [height, falling]; ring

theorem rising_falling_adjacent : ∃ u < (1 : ℝ), ∀ y ∈ Ioo u 1, Adjacent {rising, falling} rising falling y := by
  have v1 : rising.p.x ≠ rising.q.x := by simp [rising]
  have v2 : falling.p.x ≠ falling.q.x := by simp [falling]
  have hne : rising ≠ falling := fun h => by
    have := height_falling 0
    rw [← h, height_rising] at this
    norm_num at this
  have hcommon : ∀ z ∈ rising.toSet ∩ falling.toSet, z = Point2D.mk 1 1 := fun z ⟨h1, h2⟩ => by
    have e1 := ((mem_toSet_iff_height v1).mp h1).2
    have e2 := ((mem_toSet_iff_height v2).mp h2).2
    rw [height_rising] at e1
    rw [height_falling] at e2
    exact Point2D.ext (by rw [x_mk]; linarith) (by rw [y_mk]; linarith)
  have hsub : (rising.toSet ∩ falling.toSet).Subsingleton := fun a ha b hb => (hcommon a ha).trans (hcommon b hb).symm
  have m1 : Point2D.mk 1 1 ∈ rising.toSet :=
    (mem_toSet_iff_height v1).mpr ⟨by simp [span, rising], by rw [height_rising]; simp⟩
  have m2 : Point2D.mk 1 1 ∈ falling.toSet :=
    (mem_toSet_iff_height v2).mpr ⟨by simp [span, falling], by rw [height_falling]; norm_num⟩
  obtain ⟨u, -, hu, -, h⟩ := adjacent_before (S := {rising, falling}) (by simp)
    (by rintro s (rfl | rfl) <;> assumption)
    (by rintro s (rfl | rfl) t (rfl | rfl) hst
        exacts [absurd rfl hst, hsub, by rwa [inter_comm], absurd rfl hst])
    (Or.inl rfl) (Or.inr rfl) hne m1 m2 (by simp [rising]) (by simp [falling]) fun r hr _ => hr
  refine ⟨u, hu, ?_⟩
  rcases h with h | h
  · exact h
  · obtain ⟨y, hy⟩ := exists_between (show u < 1 from hu)
    have := (h y hy).2.2.1
    rw [height_rising, height_falling] at this
    linarith [hy.2]

end ComputationalGeometry.Examples
