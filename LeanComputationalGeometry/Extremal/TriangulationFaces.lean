import LeanComputationalGeometry.Extremal.Triangulation

/-!
# Triangles with disjoint interiors meet edge to edge

Two counterclockwise triangles on points in general position whose interiors
are disjoint meet in the convex hull of their shared vertices: the empty set,
one shared vertex, or one shared edge. The proof separates the interiors by a
line (Hahn–Banach), so the intersection lies on that line; on each triangle
the line cuts out the convex hull of the vertices on it (a face), and in
general position the line holds at most two of the points.

With `exists_triangulation_complete` this gives `exists_triangulation_full`:
the triangulation is a simplicial complex covering the convex hull.
-/

namespace ComputationalGeometry

open Set Point2D MeasureTheory

/-- The vertex indices of an index triple. -/
def verts {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

theorem triOf_toSet_eq {n : ℕ} (x : Fin n → Point2D) (t : Fin n × Fin n × Fin n) :
    (triOf x t).toSet = convexHull ℝ (x '' (verts t : Set (Fin n))) := by
  classical
  simp [triOf, Triangle.toSet, verts, Set.image_insert_eq]

/-- **Faces.** If a linear functional is at most `u` on `s`, the points of the
convex hull of `s` where it equals `u` are in the convex hull of the points of
`s` where it equals `u`. -/
theorem mem_convexHull_face {f : Point2D →L[ℝ] ℝ} {u : ℝ} {s : Set Point2D}
    (hs : ∀ y ∈ s, f y ≤ u) {p : Point2D} (hp : p ∈ convexHull ℝ s) (hpu : f p = u) :
    p ∈ convexHull ℝ {y ∈ s | f y = u} := by
  set K := convexHull ℝ {y ∈ s | f y = u}
  have hK : ∀ y ∈ K, f y = u := fun y hy =>
    convexHull_min (fun y hy => hy.2) (convex_hyperplane f.toLinearMap.isLinear u) hy
  have hC : Convex ℝ (K ∪ {y | f y < u}) := by
    intro y hy z hz a b ha hb hab
    have hfy : f y ≤ u := hy.elim (fun h => (hK y h).le) (fun h => le_of_lt h)
    have hfz : f z ≤ u := hz.elim (fun h => (hK z h).le) (fun h => le_of_lt h)
    have hw : f (a • y + b • z) = a * f y + b * f z := by simp
    have hu : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
    by_cases hlt : f (a • y + b • z) < u
    · exact Or.inr hlt
    left
    have heq : a * f y + b * f z = u := by
      rw [← hw]
      refine le_antisymm ?_ (not_lt.mp hlt)
      rw [hw]; nlinarith [mul_le_mul_of_nonneg_left hfy ha, mul_le_mul_of_nonneg_left hfz hb, hu]
    have hy' : a = 0 ∨ y ∈ K := by
      rcases hy with h | h
      · exact Or.inr h
      · left; by_contra ha0
        have ha' := lt_of_le_of_ne ha (Ne.symm ha0)
        have h' : f y < u := h
        nlinarith [mul_lt_mul_of_pos_left h' ha', mul_le_mul_of_nonneg_left hfz hb, hu]
    have hz' : b = 0 ∨ z ∈ K := by
      rcases hz with h | h
      · exact Or.inr h
      · left; by_contra hb0
        have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
        have h' : f z < u := h
        nlinarith [mul_lt_mul_of_pos_left h' hb', mul_le_mul_of_nonneg_left hfy ha, hu]
    rcases hy' with ha0 | hyK
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1
      rcases hz' with h | h
      · norm_num at h
      · simpa using h
    · rcases hz' with hb0 | hzK
      · have ha1 : a = 1 := by linarith
        subst hb0 ha1
        simpa using hyK
      · exact convex_convexHull ℝ _ hyK hzK ha hb hab
  have hsub : s ⊆ K ∪ {y | f y < u} := fun y hy => by
    by_cases h : f y = u
    · exact Or.inl (subset_convexHull ℝ _ ⟨hy, h⟩)
    · exact Or.inr (lt_of_le_of_ne (hs y hy) h)
  rcases convexHull_min hsub hC hp with h | h
  · exact h
  · exact absurd hpu (ne_of_lt h)

/-- Three points on a level line of a nonzero linear functional are collinear. -/
theorem orient_eq_zero_of_level {f : Point2D →L[ℝ] ℝ} (hf : ∃ w, f w ≠ 0) {u : ℝ}
    {A B C : Point2D} (hA : f A = u) (hB : f B = u) (hC : f C = u) : orient A B C = 0 := by
  by_contra hD
  obtain ⟨w, hw⟩ := hf
  have key : orient A B C • w = cross w (C - A) • (B - A) + cross (B - A) w • (C - A) := by
    ext <;> simp [orient_def, cross] <;> ring
  have := congrArg f key
  simp only [map_smul, map_add, map_sub, smul_eq_mul, hA, hB, hC, sub_self, mul_zero,
    add_zero] at this
  exact hw ((mul_eq_zero.mp this).resolve_left hD)

/-- **Separating two triangles.** Counterclockwise triangles with disjoint
interiors lie on the two sides of a line `f = u`, `f` a nonzero functional. -/
theorem exists_separating_line {a b c d e g : Point2D} (h₁ : 0 < orient a b c)
    (h₂ : 0 < orient d e g)
    (hd : Disjoint (interior (convexHull ℝ {a, b, c})) (interior (convexHull ℝ {d, e, g}))) :
    ∃ (f : Point2D →L[ℝ] ℝ) (u : ℝ), (∃ w, f w ≠ 0) ∧
      (∀ p ∈ convexHull ℝ {a, b, c}, f p ≤ u) ∧ ∀ p ∈ convexHull ℝ {d, e, g}, u ≤ f p := by
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open_open (convex_convexHull ℝ _).interior
    isOpen_interior (convex_convexHull ℝ _).interior isOpen_interior hd
  obtain ⟨p₁, hp₁⟩ := exists_mem_interior_of_ccw h₁
  obtain ⟨p₂, hp₂⟩ := exists_mem_interior_of_ccw h₂
  have hclos : ∀ s : Set Point2D, Convex ℝ s → IsClosed s → (interior s).Nonempty →
      s ⊆ closure (interior s) := fun s hs hcl hne => by
    rw [hs.closure_interior_eq_closure_of_nonempty_interior hne, hcl.closure_eq]
  have hcl : ∀ s : Set Point2D, s.Finite → IsClosed (convexHull ℝ s) := fun s hs =>
    (hs.isCompact_convexHull (𝕜 := ℝ)).isClosed
  refine ⟨f, u, ⟨p₂ - p₁, ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · have := hf1 p₁ hp₁; have := hf2 p₂ hp₂
    rw [map_sub]; linarith
  · have := hclos _ (convex_convexHull ℝ _) (hcl _ (by simp)) ⟨p₁, hp₁⟩ hp
    exact closure_minimal (fun q hq => (hf1 q hq).le) (isClosed_le f.continuous continuous_const)
      this
  · have := hclos _ (convex_convexHull ℝ _) (hcl _ (by simp)) ⟨p₂, hp₂⟩ hp
    exact closure_minimal (fun q hq => (hf2 q hq).le) (isClosed_le continuous_const f.continuous)
      this

/-- **Edge to edge.** Two counterclockwise triangles on points in general
position with disjoint interiors meet exactly in the convex hull of their
shared vertices. -/
theorem inter_eq_convexHull_shared_of_local_general_position
    {n : ℕ} {x : Fin n → Point2D} (hinj : Function.Injective x)
    {t t' : Fin n × Fin n × Fin n}
    (hx : ∀ i ∈ verts t ∪ verts t', ∀ j ∈ verts t ∪ verts t',
      ∀ k ∈ verts t ∪ verts t', i ≠ j → i ≠ k → j ≠ k →
        orient (x i) (x j) (x k) ≠ 0)
    (ht : 0 < orient (x t.1) (x t.2.1) (x t.2.2)) (ht' : 0 < orient (x t'.1) (x t'.2.1) (x t'.2.2))
    (hd : Disjoint (interior (triOf x t).toSet) (interior (triOf x t').toSet)) :
    (triOf x t).toSet ∩ (triOf x t').toSet = convexHull ℝ (x '' ↑(verts t ∩ verts t')) := by
  classical
  refine subset_antisymm ?_ (subset_inter ?_ ?_)
  rotate_left
  · rw [triOf_toSet_eq]
    exact convexHull_mono (image_mono (by simp))
  · rw [triOf_toSet_eq]
    exact convexHull_mono (image_mono (by simp))
  obtain ⟨f, u, hf0, hf1, hf2⟩ := exists_separating_line ht ht' hd
  rintro p ⟨hp1, hp2⟩
  have hpu : f p = u := le_antisymm (hf1 p hp1) (hf2 p hp2)
  change p ∈ (triOf x t).toSet at hp1
  change p ∈ (triOf x t').toSet at hp2
  have hf1' : ∀ p ∈ (triOf x t).toSet, f p ≤ u := hf1
  have hf2' : ∀ p ∈ (triOf x t').toSet, u ≤ f p := hf2
  rw [triOf_toSet_eq] at hp1 hp2 hf1' hf2'
  have k1 := mem_convexHull_face (fun y hy => hf1' y (subset_convexHull ℝ _ hy)) hp1 hpu
  have k2 := mem_convexHull_face (f := -f) (u := -u)
    (fun y hy => by simpa using hf2' y (subset_convexHull ℝ _ hy)) hp2 (by simp [hpu])
  set W1 := (verts t).filter (fun i => f (x i) = u)
  set W2 := (verts t').filter (fun i => f (x i) = u)
  have e1 : {y ∈ x '' ↑(verts t) | f y = u} = x '' ↑W1 := by
    ext y; simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, W1]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩; exact ⟨i, ⟨hi, h⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, h⟩
  have e2 : {y ∈ x '' ↑(verts t') | (-f) y = -u} = x '' ↑W2 := by
    ext y; simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, W2, neg_apply,
      neg_inj]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩; exact ⟨i, ⟨hi, h⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, h⟩
  rw [e1] at k1
  rw [e2] at k2
  -- the line holds at most two of the points
  have hline : ∀ i j k, i ∈ verts t ∪ verts t' → j ∈ verts t ∪ verts t' →
      k ∈ verts t ∪ verts t' → f (x i) = u → f (x j) = u → f (x k) = u →
        i = j ∨ i = k ∨ j = k := by
    intro i j k hi' hj' hk' hi hj hk
    by_contra h; push Not at h
    exact hx i hi' j hj' k hk' h.1 h.2.1 h.2.2
      (orient_eq_zero_of_level hf0 hi hj hk)
  have hW : W1 ∩ W2 ⊆ verts t ∩ verts t' :=
    Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  refine convexHull_mono (image_mono (Finset.coe_subset.mpr hW)) ?_
  by_cases h12 : W1 ⊆ W2
  · rwa [Finset.inter_eq_left.mpr h12]
  by_cases h21 : W2 ⊆ W1
  · rwa [Finset.inter_eq_right.mpr h21]
  exfalso
  obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp h12
  obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.mp h21
  have hiu := (Finset.mem_filter.mp hi1).2
  have hju := (Finset.mem_filter.mp hj2).2
  have s1 : x '' ↑W1 ⊆ {x i} := by
    rintro _ ⟨k, hk, rfl⟩
    rcases hline i j k
      (Finset.mem_union_left _ (Finset.mem_filter.mp hi1).1)
      (Finset.mem_union_right _ (Finset.mem_filter.mp hj2).1)
      (Finset.mem_union_left _ (Finset.mem_filter.mp hk).1)
      hiu hju (Finset.mem_filter.mp hk).2 with h | h | h
    · exact absurd (h ▸ hi1) hj1
    · rw [h]; rfl
    · exact absurd (h ▸ hk) hj1
  have s2 : x '' ↑W2 ⊆ {x j} := by
    rintro _ ⟨k, hk, rfl⟩
    rcases hline j i k
      (Finset.mem_union_right _ (Finset.mem_filter.mp hj2).1)
      (Finset.mem_union_left _ (Finset.mem_filter.mp hi1).1)
      (Finset.mem_union_right _ (Finset.mem_filter.mp hk).1)
      hju hiu (Finset.mem_filter.mp hk).2 with h | h | h
    · exact absurd (h ▸ hj2) hi2
    · rw [h]; rfl
    · exact absurd (h ▸ hk) hi2
  have p1 := convexHull_mono s1 k1
  have p2 := convexHull_mono s2 k2
  rw [convexHull_singleton, mem_singleton_iff] at p1 p2
  have : i = j := hinj (p1.symm.trans p2)
  exact hi2 (this ▸ hj2)

/-- If the full indexed configuration has no collinear triples, then the
shared-face intersection formula follows from the local version. -/
theorem inter_eq_convexHull_shared {n : ℕ} {x : Fin n → Point2D} (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) {t t' : Fin n × Fin n × Fin n}
    (ht : 0 < orient (x t.1) (x t.2.1) (x t.2.2)) (ht' : 0 < orient (x t'.1) (x t'.2.1) (x t'.2.2))
    (hd : Disjoint (interior (triOf x t).toSet) (interior (triOf x t').toSet)) :
    (triOf x t).toSet ∩ (triOf x t').toSet = convexHull ℝ (x '' ↑(verts t ∩ verts t')) := by
  have hinj : Function.Injective x := fun i j h => by
    by_contra hne
    exact distinct_of_noThree hx hn hne h
  exact inter_eq_convexHull_shared_of_local_general_position hinj
    (by
      intro i hi j hj k hk hij hik hjk
      exact hx i j k hij hik hjk)
    ht ht' hd

/-- **Two triangles of a triangulation share nothing, a vertex or an edge.** -/
theorem inter_trichotomy {n : ℕ} {x : Fin n → Point2D} (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) {t t' : Fin n × Fin n × Fin n}
    (ht : 0 < orient (x t.1) (x t.2.1) (x t.2.2)) (ht' : 0 < orient (x t'.1) (x t'.2.1) (x t'.2.2))
    (hd : Disjoint (interior (triOf x t).toSet) (interior (triOf x t').toSet)) :
    (triOf x t).toSet ∩ (triOf x t').toSet = ∅ ∨
      (∃ i ∈ verts t ∩ verts t', (triOf x t).toSet ∩ (triOf x t').toSet = {x i}) ∨
      (∃ i ∈ verts t ∩ verts t', ∃ j ∈ verts t ∩ verts t', i ≠ j ∧
        (triOf x t).toSet ∩ (triOf x t').toSet = segment ℝ (x i) (x j)) := by
  classical
  rw [inter_eq_convexHull_shared hn hx ht ht' hd]
  set I := verts t ∩ verts t'
  -- three shared vertices would make the triangles equal
  have hI : I.card ≤ 2 := by
    by_contra h3; push Not at h3
    have hsub : I ⊆ verts t := Finset.inter_subset_left
    have heq : I = verts t := Finset.eq_of_subset_of_card_le hsub (by
      have : (verts t).card ≤ 3 := Finset.card_le_three
      omega)
    have hT : (triOf x t).toSet ⊆ (triOf x t').toSet := by
      rw [triOf_toSet_eq, triOf_toSet_eq, ← heq]
      exact convexHull_mono (image_mono (by simp [I]))
    obtain ⟨p, hp⟩ := exists_mem_interior_of_ccw ht
    exact Set.disjoint_left.mp hd hp (interior_mono hT hp)
  interval_cases h : I.card
  · left; rw [Finset.card_eq_zero.mp h]; simp
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    right; left
    refine ⟨i, by rw [hi]; simp, ?_⟩
    rw [hi]; simp
  · obtain ⟨i, j, hij, hIe⟩ := Finset.card_eq_two.mp h
    right; right
    refine ⟨i, by rw [hIe]; simp, j, by rw [hIe]; simp, hij, ?_⟩
    rw [hIe, Finset.coe_pair, image_pair, convexHull_pair]

/-- **Triangulation of a point set in general position, complete form.** For
`n ≥ 3` points with no three on a line and `h = hullCount x` hull vertices,
there are `2n − h − 2` counterclockwise triangles on the points, using every
point as a vertex, with disjoint interiors, covering exactly the convex hull,
with areas adding up to its Lebesgue measure, any two of which meet in the
empty set, one shared vertex or one shared edge. -/
theorem exists_triangulation_full {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    ∃ G : Finset (Fin n × Fin n × Fin n), G.card + hullCount x + 2 = 2 * n ∧
      (∀ t ∈ G, 0 < orient (x t.1) (x t.2.1) (x t.2.2)) ∧
      (∀ i, ∃ t ∈ G, i ∈ verts t) ∧
      (G : Set (Fin n × Fin n × Fin n)).PairwiseDisjoint (fun t => interior (triOf x t).toSet) ∧
      (⋃ t ∈ G, (triOf x t).toSet) = convexHull ℝ (Set.range x) ∧
      ∑ t ∈ G, volume (triOf x t).toSet = volume (convexHull ℝ (Set.range x)) ∧
      ∀ t ∈ G, ∀ t' ∈ G, t ≠ t' →
        (triOf x t).toSet ∩ (triOf x t').toSet = ∅ ∨
        (∃ i ∈ verts t ∩ verts t', (triOf x t).toSet ∩ (triOf x t').toSet = {x i}) ∨
        (∃ i ∈ verts t ∩ verts t', ∃ j ∈ verts t ∩ verts t', i ≠ j ∧
          (triOf x t).toSet ∩ (triOf x t').toSet = segment ℝ (x i) (x j)) := by
  obtain ⟨-, G, hcard, hccw, hv, hdisj, hunion, harea⟩ := exists_triangulation_complete x hn hx
  refine ⟨G, hcard, hccw, fun i => ?_, hdisj, hunion, harea, fun t ht t' ht' hne =>
    inter_trichotomy hn hx (hccw t ht) (hccw t' ht') (hdisj ht ht' hne)⟩
  obtain ⟨t, ht, h⟩ := hv i
  exact ⟨t, ht, by rcases h with rfl | rfl | rfl <;> simp [verts]⟩

end ComputationalGeometry
