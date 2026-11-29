import LeanComputationalGeometry.Extremal.KEdge

/-!
# 0-edges, ≤1-edges and `cr̄(K₇) = 9`

- `IsHullEdge x i j`: every other point is strictly left of `x i → x j`.
  A directed hull edge leaves a hull vertex (`not_mem_convexHull_of_isHullEdge`,
  via the face lemma of `TriangulationFaces`), each hull vertex has exactly
  one outgoing and at least one incoming hull edge
  (`exists_isHullEdge_out`, `exists_isHullEdge_in`: separate the vertex from
  the hull of the others by a line, Hahn–Banach; the other points are then
  totally ordered by angle, `angle_trans`, and the last one gives the edge).
- `ek_zero_eq_hullCount`: `e₀ = h` in general position, so `e₀ ≥ 3`.
- `ek_one_bound`: for `n ≥ 5`, `h (max 3 (h − 1) + 2) ≤ e₁ + h²`. For a hull
  vertex `v`, the 0-edges of the configuration without `v` are 0-edges of the
  whole one or 1-edges whose lone point is `v`; there are at least
  `max 3 (h − 1)` of them and at most `e₀ − 2` of the first kind. Hence
  `E_{≤1} ≥ 9` when `h = 3` or `h ≥ 5`, and `E_{≤1} ≥ 8` when `h = 4`
  (`ekLe_one_ge`); the known bound `E_{≤1} ≥ 9` for `h = 4` is not proved here.
- `crossings_seven_ge_nine`, `rectilinearCrossing_seven`: `cr̄(K₇) = 9`, from
  `crossings_add_sum_ek` (`crossings = 105 − 4 e₁ − 6 e₂`), `Σ e_k = 21` and
  the bounds above, with the drawing of `exists_seven_le_nine`.
-/

namespace ComputationalGeometry

open Point2D Finset

variable {n : ℕ}

/-- `i → j` is a directed hull edge: every other point is strictly on its left. -/
def IsHullEdge (x : Fin n → Point2D) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → 0 < orient (x i) (x j) (x k)

theorem leftCount_eq_zero_iff {x : Fin n → Point2D} (hx : NoThreeCollinear x) {i j : Fin n}
    (hij : i ≠ j) : leftCount x j i = 0 ↔ IsHullEdge x i j := by
  classical
  rw [leftCount_swap, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    refine ⟨hij, fun k hki hkj => ?_⟩
    have := h (mem_univ k); push Not at this
    exact lt_of_le_of_ne this (Ne.symm (hx i j k hij (Ne.symm hki) (Ne.symm hkj)))
  · rintro ⟨-, h⟩ k -
    by_cases hki : k = i
    · subst hki; simp
    by_cases hkj : k = j
    · subst hkj; simp
    exact not_lt.mpr (h k hki hkj).le

theorem edgeLevel_eq_zero_iff {x : Fin n → Point2D} (hx : NoThreeCollinear x) {i j : Fin n}
    (hij : i ≠ j) : edgeLevel x i j = 0 ↔ IsHullEdge x i j ∨ IsHullEdge x j i := by
  rw [← leftCount_eq_zero_iff hx hij, ← leftCount_eq_zero_iff hx (Ne.symm hij)]
  unfold edgeLevel; omega

theorem exists_third {i j : Fin n} (hn : 3 ≤ n) : ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  have : 0 < ((univ.erase i).erase j).card := by
    have h1 := card_erase_le (s := univ.erase i) (a := j)
    have h2 : (univ.erase i).card = n - 1 := by simp
    have h3 : (univ.erase i).card - 1 ≤ ((univ.erase i).erase j).card := pred_card_le_card_erase
    omega
  obtain ⟨k, hk⟩ := card_pos.mp this
  simp only [mem_erase, mem_univ, and_true] at hk
  exact ⟨k, hk.2, hk.1⟩

theorem not_isHullEdge_both {x : Fin n → Point2D} (hn : 3 ≤ n) {i j : Fin n}
    (h : IsHullEdge x i j) (h' : IsHullEdge x j i) : False := by
  obtain ⟨k, hki, hkj⟩ := exists_third (i := i) (j := j) hn
  have a := h.2 k hki hkj
  have b := h'.2 k hkj hki
  rw [orient_swap₁₂] at b; linarith

/-- A tail of at most one directed hull edge. -/
theorem isHullEdge_unique {x : Fin n → Point2D} {i j j' : Fin n} (h : IsHullEdge x i j)
    (h' : IsHullEdge x i j') : j = j' := by
  by_contra hne
  have a := h.2 j' h'.1.symm (Ne.symm hne)
  have b := h'.2 j h.1.symm hne
  rw [orient_swap₂₃] at b; linarith

/-- The functional `p ↦ cross v p`. -/
noncomputable def crossL (v : Point2D) : Point2D →L[ℝ] ℝ :=
  v.x • EuclideanSpace.proj (1 : Fin 2) - v.y • EuclideanSpace.proj (0 : Fin 2)

theorem crossL_apply (v p : Point2D) : crossL v p = cross v p := by
  simp [crossL, cross, Point2D.x, Point2D.y]

/-- **The tail of a hull edge is a hull vertex.** -/
theorem not_mem_convexHull_of_isHullEdge {x : Fin n → Point2D} (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) {i j : Fin n} (h : IsHullEdge x i j) :
    x i ∉ convexHull ℝ (x '' {k | k ≠ i}) := by
  have hinj : Function.Injective x := fun a b e => by
    by_contra hne; exact distinct_of_noThree hx hn hne e
  set f := crossL (x j - x i)
  have hf : ∀ p, orient (x i) (x j) p = f p - f (x i) := fun p => by
    simp only [f, crossL_apply, orient_def, cross, x_sub, y_sub]; ring
  intro hmem
  have hle : ∀ y ∈ x '' {k | k ≠ i}, (-f) y ≤ -f (x i) := by
    rintro _ ⟨k, hk, rfl⟩
    have : 0 ≤ orient (x i) (x j) (x k) := by
      by_cases hkj : k = j
      · subst hkj; simp
      · exact (h.2 k hk hkj).le
    rw [hf] at this
    simp only [neg_apply]; linarith
  have := mem_convexHull_face hle hmem rfl
  have hsub : {y ∈ x '' {k | k ≠ i} | (-f) y = -f (x i)} ⊆ {x j} := by
    rintro _ ⟨⟨k, hk, rfl⟩, hk'⟩
    simp only [neg_apply, neg_inj] at hk'
    by_contra hkj
    have hkj' : k ≠ j := fun e => hkj (by rw [e]; rfl)
    have := h.2 k hk hkj'
    rw [hf, hk'] at this; simp at this
  have := convexHull_mono hsub this
  rw [convexHull_singleton, Set.mem_singleton_iff] at this
  exact h.1 (hinj this)

/-- **Angular order in an open half-plane.** If `a, b, c` are on the side
`f < f P` of a line through `P`, the angular order around `P` is transitive. -/
theorem angle_trans {f : Point2D →L[ℝ] ℝ} {P a b c : Point2D} (ha : f a < f P) (hb : f b < f P)
    (hc : f c < f P) (h₁ : 0 < orient P a b) (h₂ : 0 < orient P b c) : 0 < orient P a c := by
  have key : orient P a b • (c - P) + orient P b c • (a - P) + orient P c a • (b - P) = 0 := by
    ext <;> simp [orient_def] <;> ring
  have := congrArg f key
  simp only [map_add, map_smul, map_sub, map_zero, smul_eq_mul] at this
  have e : orient P c a = -orient P a c := by simp only [orient_def]; ring
  rw [e] at this
  nlinarith [mul_pos h₁ (sub_pos.mpr hc), mul_pos h₂ (sub_pos.mpr ha)]

/-- Separating a hull vertex from the other points. -/
theorem exists_sep_functional {x : Fin n → Point2D} {i : Fin n}
    (hi : x i ∉ convexHull ℝ (x '' {k | k ≠ i})) :
    ∃ f : Point2D →L[ℝ] ℝ, ∀ k, k ≠ i → f (x k) < f (x i) := by
  have hcl : IsClosed (convexHull ℝ (x '' {k | k ≠ i})) :=
    ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hi
  exact ⟨f, fun k hk => (h1 _ (subset_convexHull ℝ _ ⟨k, hk, rfl⟩)).trans h2⟩

/-- **A hull vertex has an outgoing hull edge.** -/
theorem exists_isHullEdge_out {x : Fin n → Point2D} (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    {i : Fin n} (hi : x i ∉ convexHull ℝ (x '' {k | k ≠ i})) : ∃ j, IsHullEdge x i j := by
  classical
  obtain ⟨f, hf⟩ := exists_sep_functional hi
  obtain ⟨k₀, hk₀, -⟩ := exists_third (i := i) (j := i) hn
  obtain ⟨j, hj, hmax⟩ := exists_max_image (univ.erase i) (leftCount x i)
    ⟨k₀, mem_erase.mpr ⟨hk₀, mem_univ _⟩⟩
  have hji : j ≠ i := (mem_erase.mp hj).1
  refine ⟨j, hji.symm, fun l hli hlj => ?_⟩
  by_contra hneg
  have hlt : 0 < orient (x i) (x l) (x j) := by
    have := lt_of_le_of_ne (not_lt.mp hneg) (hx i j l hji.symm hli.symm hlj.symm)
    rw [orient_swap₂₃]; linarith
  have hsub : univ.filter (fun m => 0 < orient (x i) (x j) (x m)) ⊂
      univ.filter (fun m => 0 < orient (x i) (x l) (x m)) := by
    refine ssubset_iff_of_subset (fun m hm => ?_) |>.mpr ⟨j, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hm ⊢
      have hmi : m ≠ i := fun e => by rw [e] at hm; simp at hm
      exact angle_trans (hf l hli) (hf j hji) (hf m hmi) hlt hm
    · simpa using hlt
    · simp
  have := card_lt_card hsub
  have := hmax l (mem_erase.mpr ⟨hli, mem_univ _⟩)
  unfold leftCount at this
  omega

/-- **A hull vertex has an incoming hull edge.** -/
theorem exists_isHullEdge_in {x : Fin n → Point2D} (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    {i : Fin n} (hi : x i ∉ convexHull ℝ (x '' {k | k ≠ i})) : ∃ j, IsHullEdge x j i := by
  classical
  obtain ⟨f, hf⟩ := exists_sep_functional hi
  obtain ⟨k₀, hk₀, -⟩ := exists_third (i := i) (j := i) hn
  obtain ⟨j, hj, hmax⟩ := exists_max_image (univ.erase i) (fun k => leftCount x k i)
    ⟨k₀, mem_erase.mpr ⟨hk₀, mem_univ _⟩⟩
  have hji : j ≠ i := (mem_erase.mp hj).1
  refine ⟨j, hji, fun l hlj hli => ?_⟩
  by_contra hneg
  -- `l` comes after `j` around `x i`
  have hlt : 0 < orient (x i) (x j) (x l) := by
    have := lt_of_le_of_ne (not_lt.mp hneg) (hx j i l hji hlj.symm hli.symm)
    rw [orient_swap₁₂] at this; linarith
  have hsub : univ.filter (fun m => 0 < orient (x j) (x i) (x m)) ⊂
      univ.filter (fun m => 0 < orient (x l) (x i) (x m)) := by
    refine ssubset_iff_of_subset (fun m hm => ?_) |>.mpr ⟨j, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hm ⊢
      have hmi : m ≠ i := fun e => by rw [e] at hm; simp at hm
      have hm' : 0 < orient (x i) (x m) (x j) := by rw [orient_rotate]; exact hm
      rw [← orient_rotate]
      exact angle_trans (hf m hmi) (hf j hji) (hf l hli) hm' hlt
    · simp only [mem_filter, mem_univ, true_and]
      rw [← orient_rotate]; exact hlt
    · simp
  have := card_lt_card hsub
  have := hmax l (mem_erase.mpr ⟨hli, mem_univ _⟩)
  unfold leftCount at this
  omega

/-- The directed hull edges. -/
noncomputable def hullEdges (x : Fin n → Point2D) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun e => IsHullEdge x e.1 e.2

theorem mem_hullEdges {x : Fin n → Point2D} {e : Fin n × Fin n} :
    e ∈ hullEdges x ↔ IsHullEdge x e.1 e.2 := by
  classical
  simp [hullEdges]

/-- **`e₀` counts directed hull edges.** -/
theorem ek_zero_eq_card_hullEdges {x : Fin n → Point2D} (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ek x 0 = (hullEdges x).card := by
  classical
  refine card_bij' (fun e _ => if IsHullEdge x e.1 e.2 then e else e.swap)
    (fun d _ => if d.1 < d.2 then d else d.swap) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hlt, h0⟩ := mem_kEdges.mp he
    rcases (edgeLevel_eq_zero_iff hx hlt.ne).mp h0 with h | h
    · simp [h, mem_hullEdges]
    · have : ¬ IsHullEdge x e.1 e.2 := fun h' => not_isHullEdge_both hn h' h
      simp [this, mem_hullEdges, h]
  · intro d hd
    have h := mem_hullEdges.mp hd
    rcases lt_or_gt_of_ne h.1 with hlt | hlt
    · simp only [hlt, ↓reduceIte]
      exact mem_kEdges.mpr ⟨hlt, (edgeLevel_eq_zero_iff hx hlt.ne).mpr (Or.inl h)⟩
    · simp only [not_lt.mpr hlt.le, ↓reduceIte]
      exact mem_kEdges.mpr ⟨hlt, (edgeLevel_eq_zero_iff hx hlt.ne).mpr (Or.inr h)⟩
  · intro e he
    obtain ⟨hlt, -⟩ := mem_kEdges.mp he
    by_cases h : IsHullEdge x e.1 e.2
    · simp [h, hlt]
    · simp [h, not_lt.mpr hlt.le]
  · intro d hd
    have h := mem_hullEdges.mp hd
    by_cases hlt : d.1 < d.2
    · simp [hlt, h]
    · have : ¬ IsHullEdge x d.2 d.1 := fun h' => not_isHullEdge_both hn h h'
      simp [hlt, this]

/-- **`e₀ = h`**: the 0-edges are the edges of the convex hull. -/
theorem ek_zero_eq_hullCount {x : Fin n → Point2D} (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ek x 0 = hullCount x := by
  classical
  rw [ek_zero_eq_card_hullEdges hn hx, hullCount]
  refine card_bij (fun d _ => d.1) ?_ ?_ ?_
  · intro d hd
    simpa using not_mem_convexHull_of_isHullEdge hn hx (mem_hullEdges.mp hd)
  · intro d hd d' hd' h
    exact Prod.ext h (isHullEdge_unique (mem_hullEdges.mp hd) (h ▸ mem_hullEdges.mp hd'))
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, hj⟩ := exists_isHullEdge_out hn hx hi
    exact ⟨(i, j), mem_hullEdges.mpr hj, rfl⟩

theorem three_le_ek_zero {x : Fin n → Point2D} (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    3 ≤ ek x 0 := by
  rw [ek_zero_eq_hullCount hn hx]; exact three_le_hullCount hn hx

theorem hullCount_le (x : Fin n → Point2D) : hullCount x ≤ n := by
  classical
  unfold hullCount
  exact (card_filter_le _ _).trans (by simp)

theorem ek_eq_zero_of_lt {x : Fin n → Point2D} (hx : NoThreeCollinear x) {k : ℕ} (hk : n - 2 < 2 * k) :
    ek x k = 0 := by
  rw [ek, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hlt, hlev⟩ := mem_kEdges.mp he
  have := two_mul_edgeLevel_le hx hlt.ne
  omega

/-! ## Removing a hull vertex -/

section Remove

variable {m : ℕ} (x : Fin (m + 1) → Point2D) (v : Fin (m + 1))

theorem leftCount_succAbove (a b : Fin m) :
    leftCount x (v.succAbove a) (v.succAbove b) = leftCount (x ∘ v.succAbove) a b +
      if 0 < orient (x (v.succAbove a)) (x (v.succAbove b)) (x v) then 1 else 0 := by
  classical
  unfold leftCount
  rw [card_filter, card_filter, Fin.sum_univ_succAbove _ v, add_comm]
  rfl

theorem noThreeCollinear_succAbove {x} (hx : NoThreeCollinear x) :
    NoThreeCollinear (x ∘ v.succAbove) := fun _ _ _ hab hac hbc =>
  hx _ _ _ (Fin.succAbove_right_injective.ne hab) (Fin.succAbove_right_injective.ne hac)
    (Fin.succAbove_right_injective.ne hbc)

/-- Hull vertices other than `v` stay hull vertices. -/
theorem hullCount_le_succAbove : hullCount x ≤ hullCount (x ∘ v.succAbove) + 1 := by
  classical
  unfold hullCount
  have hsub : (univ.filter fun i => x i ∉ convexHull ℝ (x '' {j | j ≠ i})) ⊆
      insert v ((univ.filter fun a => (x ∘ v.succAbove) a ∉
        convexHull ℝ ((x ∘ v.succAbove) '' {b | b ≠ a})).map (Fin.succAboveEmb v)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    by_cases hiv : i = v
    · exact mem_insert.mpr (Or.inl hiv)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hiv
    refine mem_insert_of_mem (mem_map.mpr ⟨a, ?_, rfl⟩)
    simp only [mem_filter, mem_univ, true_and]
    intro ha
    refine hi (convexHull_mono ?_ ha)
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨v.succAbove b, Fin.succAbove_right_injective.ne hb, rfl⟩
  refine (card_le_card hsub).trans ?_
  refine (card_insert_le _ _).trans ?_
  rw [card_map]

/-- The 1-edges whose lone point is `v`. -/
noncomputable def loneEdges : Finset (Fin (m + 1) × Fin (m + 1)) := by
  classical
  exact (kEdges x 1).filter fun e => e.1 ≠ v ∧ e.2 ≠ v ∧
    ((0 < orient (x e.1) (x e.2) (x v) ∧ leftCount x e.1 e.2 = 1) ∨
      (0 < orient (x e.2) (x e.1) (x v) ∧ leftCount x e.2 e.1 = 1))

variable {x}

theorem mem_loneEdges {e : Fin (m + 1) × Fin (m + 1)} :
    e ∈ loneEdges x v ↔ e ∈ kEdges x 1 ∧ e.1 ≠ v ∧ e.2 ≠ v ∧
      ((0 < orient (x e.1) (x e.2) (x v) ∧ leftCount x e.1 e.2 = 1) ∨
        (0 < orient (x e.2) (x e.1) (x v) ∧ leftCount x e.2 e.1 = 1)) := by
  classical
  simp [loneEdges]

theorem two_le_of_left {i j a b : Fin (m + 1)} (hab : a ≠ b)
    (ha : 0 < orient (x i) (x j) (x a)) (hb : 0 < orient (x i) (x j) (x b)) :
    2 ≤ leftCount x i j := by
  classical
  unfold leftCount
  rw [← card_pair hab]
  exact card_le_card fun y hy => by
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simpa

/-- Different lone points give different 1-edges (`n ≥ 5`). -/
theorem disjoint_loneEdges (hm : 5 ≤ m + 1) (hx : NoThreeCollinear x) {v w : Fin (m + 1)}
    (hvw : v ≠ w) : Disjoint (loneEdges x v) (loneEdges x w) := by
  rw [disjoint_left]
  intro e hv hw
  obtain ⟨he, -, -, hv⟩ := (mem_loneEdges v).mp hv
  obtain ⟨-, -, -, hw⟩ := (mem_loneEdges w).mp hw
  have hne := (mem_kEdges.mp he).1.ne
  have hs := leftCount_add_leftCount hx hne
  rcases hv with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hw with ⟨c, d⟩ | ⟨c, d⟩
  · have := two_le_of_left hvw a c; omega
  · omega
  · omega
  · have := two_le_of_left hvw a c; omega

/-- **The 0-edges without `v`.** For a hull vertex `v` of `n ≥ 5` points, the
hull vertices of the other points, plus two, are at most the 1-edges with lone
point `v` plus `e₀`. -/
theorem hullCount_succAbove_le (hm : 5 ≤ m + 1) (hx : NoThreeCollinear x)
    (hv : x v ∉ convexHull ℝ (x '' {k | k ≠ v})) :
    hullCount (x ∘ v.succAbove) + 2 ≤ (loneEdges x v).card + ek x 0 := by
  classical
  have hy := noThreeCollinear_succAbove v hx
  set s := v.succAbove
  have hs : StrictMono s := Fin.strictMono_succAbove v
  set avoid := (kEdges x 0).filter fun e => e.1 ≠ v ∧ e.2 ≠ v
  -- 0-edges without `v` are lone 1-edges or 0-edges avoiding `v`
  have hmap : ek (x ∘ s) 0 ≤ (loneEdges x v ∪ avoid).card := by
    refine card_le_card_of_injOn (fun e => (s e.1, s e.2)) ?_ ?_
    · intro e he
      obtain ⟨hlt, h0⟩ := mem_kEdges.mp (mem_coe.mp he)
      have hlt' : s e.1 < s e.2 := hs hlt
      have h1 : leftCount x (s e.1) (s e.2) = leftCount (x ∘ s) e.1 e.2 +
          if 0 < orient (x (s e.1)) (x (s e.2)) (x v) then 1 else 0 :=
        leftCount_succAbove x v e.1 e.2
      have h2 : leftCount x (s e.2) (s e.1) = leftCount (x ∘ s) e.2 e.1 +
          if 0 < orient (x (s e.2)) (x (s e.1)) (x v) then 1 else 0 :=
        leftCount_succAbove x v e.2 e.1
      have hsum := leftCount_add_leftCount hx hlt'.ne
      have hsum' := leftCount_add_leftCount hy hlt.ne
      have hv1 : s e.1 ≠ v := Fin.succAbove_ne v e.1
      have hv2 : s e.2 ≠ v := Fin.succAbove_ne v e.2
      have hor : orient (x (s e.2)) (x (s e.1)) (x v) = -orient (x (s e.1)) (x (s e.2)) (x v) :=
        orient_swap₁₂ _ _ _
      have hnz := hx (s e.1) (s e.2) v hlt'.ne hv1 hv2
      unfold edgeLevel at h0
      rw [mem_coe, mem_union]
      show (s e.1, s e.2) ∈ loneEdges x v ∨ (s e.1, s e.2) ∈ avoid
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · -- `v` right of `s e.1 → s e.2`
        have hp : 0 < orient (x (s e.2)) (x (s e.1)) (x v) := by rw [hor]; linarith
        simp only [not_lt.mpr hneg.le, hp, ↓reduceIte] at h1 h2
        by_cases hz : leftCount (x ∘ s) e.1 e.2 = 0
        · right
          refine mem_filter.mpr ⟨mem_kEdges.mpr ⟨hlt', ?_⟩, hv1, hv2⟩
          dsimp only; unfold edgeLevel; omega
        · left
          refine (mem_loneEdges v).mpr ⟨mem_kEdges.mpr ⟨hlt', ?_⟩, hv1, hv2, Or.inr ⟨hp, ?_⟩⟩
          · dsimp only; unfold edgeLevel; omega
          · dsimp only; omega
      · have hn' : ¬ 0 < orient (x (s e.2)) (x (s e.1)) (x v) := by rw [hor]; linarith
        simp only [hpos, hn', ↓reduceIte] at h1 h2
        by_cases hz : leftCount (x ∘ s) e.2 e.1 = 0
        · right
          refine mem_filter.mpr ⟨mem_kEdges.mpr ⟨hlt', ?_⟩, hv1, hv2⟩
          dsimp only; unfold edgeLevel; omega
        · left
          refine (mem_loneEdges v).mpr ⟨mem_kEdges.mpr ⟨hlt', ?_⟩, hv1, hv2, Or.inl ⟨hpos, ?_⟩⟩
          · dsimp only; unfold edgeLevel; omega
          · dsimp only; omega
    · intro e _ e' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2)
  -- two 0-edges at `v`
  have hn3 : 3 ≤ m + 1 := by omega
  obtain ⟨w, hw⟩ := exists_isHullEdge_out hn3 hx hv
  obtain ⟨u, hu⟩ := exists_isHullEdge_in hn3 hx hv
  have huw : u ≠ w := fun e => not_isHullEdge_both hn3 hw (e ▸ hu)
  let srt : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) × Fin (m + 1) := fun a b =>
    if a < b then (a, b) else (b, a)
  have hsrt : ∀ {a b}, IsHullEdge x a b → srt a b ∈ kEdges x 0 := fun {a b} h => by
    simp only [srt]
    split_ifs with hab
    · exact mem_kEdges.mpr ⟨hab, (edgeLevel_eq_zero_iff hx hab.ne).mpr (Or.inl h)⟩
    · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) h.1.symm
      exact mem_kEdges.mpr ⟨hba, (edgeLevel_eq_zero_iff hx hba.ne).mpr (Or.inr h)⟩
  have hsrt2 : ∀ a b, srt a b = (a, b) ∨ srt a b = (b, a) := fun a b => by
    simp only [srt]; split_ifs <;> simp
  have hv_in : ∀ a b, v = a ∨ v = b → (srt a b).1 = v ∨ (srt a b).2 = v := fun a b h => by
    rcases hsrt2 a b with e | e <;> rw [e] <;> rcases h with rfl | rfl <;> simp
  have p1 := hsrt hw
  have p2 := hsrt hu
  have hp12 : srt v w ≠ srt u v := by
    intro e
    rcases hsrt2 v w with h1 | h1 <;> rcases hsrt2 u v with h2 | h2 <;> rw [h1, h2] at e <;>
      simp only [Prod.mk.injEq] at e <;>
      first | exact huw e.2.symm | exact huw e.1.symm | exact hw.1 e.2.symm | exact hw.1 e.1.symm
  have hnot : ∀ p, (p.1 = v ∨ p.2 = v) → p ∉ avoid := fun p hp hpa => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hpa
    rcases hp with h | h
    · exact h1 h
    · exact h2 h
  have havoid : avoid.card + 2 ≤ ek x 0 := by
    have hsub : insert (srt v w) (insert (srt u v) avoid) ⊆ kEdges x 0 := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact p1
      rcases mem_insert.mp hp with rfl | hp
      · exact p2
      · exact (mem_filter.mp hp).1
    have := card_le_card hsub
    rw [card_insert_of_notMem, card_insert_of_notMem (hnot _ (hv_in u v (Or.inr rfl)))] at this
    · exact this
    · rw [mem_insert, not_or]
      exact ⟨hp12, hnot _ (hv_in v w (Or.inl rfl))⟩
  have := card_union_le (loneEdges x v) avoid
  rw [← ek_zero_eq_hullCount (by omega) hy]
  omega

end Remove

/-- **A bound on `≤1`-edges.** For `n ≥ 5` points in general position with
`h` hull vertices, `h (max 3 (h − 1) + 2) ≤ e₁ + h²`. -/
theorem ek_one_bound {m : ℕ} {x : Fin (m + 1) → Point2D} (hm : 5 ≤ m + 1)
    (hx : NoThreeCollinear x) :
    hullCount x * (max 3 (hullCount x - 1) + 2) ≤ ek x 1 + hullCount x * hullCount x := by
  classical
  set H := univ.filter fun i => x i ∉ convexHull ℝ (x '' {j | j ≠ i})
  have hH : H.card = hullCount x := rfl
  have hlone : ∑ v ∈ H, (loneEdges x v).card ≤ ek x 1 := by
    rw [← card_biUnion fun v _ w _ hvw => disjoint_loneEdges hm hx hvw]
    exact card_le_card (biUnion_subset.mpr fun v _ => filter_subset _ _)
  have hper : ∀ v ∈ H, max 3 (hullCount x - 1) + 2 ≤ (loneEdges x v).card + ek x 0 := by
    intro v hv
    have hv' : x v ∉ convexHull ℝ (x '' {k | k ≠ v}) := (mem_filter.mp hv).2
    have h1 := hullCount_succAbove_le v hm hx hv'
    have h2 := three_le_hullCount (by omega : 3 ≤ m) (noThreeCollinear_succAbove v hx)
    have h3 := hullCount_le_succAbove x v
    omega
  have := sum_le_sum hper
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, hH,
    ek_zero_eq_hullCount (by omega) hx] at this
  have := Nat.mul_comm (hullCount x) (max 3 (hullCount x - 1) + 2)
  omega

/-- `E_{≤1} ≥ 9`, except that for four hull vertices only `E_{≤1} ≥ 8` is
proved here. -/
theorem ekLe_one_ge {m : ℕ} {x : Fin (m + 1) → Point2D} (hm : 5 ≤ m + 1)
    (hx : NoThreeCollinear x) : 9 ≤ ekLe x 1 ∨ (hullCount x = 4 ∧ 8 ≤ ekLe x 1) := by
  have hb := ek_one_bound hm hx
  have h0 := ek_zero_eq_hullCount (by omega) hx
  have h3 := three_le_hullCount (by omega) hx
  simp only [ekLe, sum_range_succ, sum_range_zero, zero_add]
  rcases Nat.lt_or_ge (hullCount x) 5 with h | h
  · interval_cases hh : hullCount x
    · left; simp at hb; omega
    · right; simp at hb; omega
  · left
    have : max 3 (hullCount x - 1) = hullCount x - 1 := max_eq_right (by omega)
    rw [this] at hb
    have : hullCount x * (hullCount x - 1 + 2) = hullCount x * hullCount x + hullCount x := by
      rw [show hullCount x - 1 + 2 = hullCount x + 1 by omega]; ring
    omega

/-- **`cr̄(K₇) ≥ 9`.** -/
theorem crossings_seven_ge_nine (x : Fin 7 → Point2D) (hx : NoThreeCollinear x) :
    9 ≤ crossings x := by
  have hid := crossings_add_sum_ek hx
  have hsum := sum_ek hx
  have hb := ek_one_bound (m := 6) (by norm_num) hx
  have h0 := ek_zero_eq_hullCount (by norm_num) hx
  have h3 := three_le_hullCount (by norm_num) hx
  have h7 := hullCount_le x
  have e3 := ek_eq_zero_of_lt hx (k := 3) (by norm_num)
  have e4 := ek_eq_zero_of_lt hx (k := 4) (by norm_num)
  have e5 := ek_eq_zero_of_lt hx (k := 5) (by norm_num)
  have e6 := ek_eq_zero_of_lt hx (k := 6) (by norm_num)
  have c74 : Nat.choose 7 4 = 35 := by decide
  have c72 : Nat.choose 7 2 = 21 := by decide
  simp only [sum_range_succ, sum_range_zero] at hid hsum
  norm_num at hid hsum
  interval_cases hh : hullCount x <;> simp at hb <;> omega

/-- **The rectilinear crossing number of `K₇` is 9.** -/
theorem rectilinearCrossing_seven :
    (∀ x : Fin 7 → Point2D, NoThreeCollinear x → 9 ≤ crossings x) ∧
      ∃ x : Fin 7 → Point2D, NoThreeCollinear x ∧ crossings x = 9 := by
  refine ⟨crossings_seven_ge_nine, ?_⟩
  obtain ⟨x, hx, h⟩ := exists_seven_le_nine
  exact ⟨x, hx, le_antisymm h (crossings_seven_ge_nine x hx)⟩

/-- `cr̄(K₈) ≥ 18`, from `cr̄(K₇) = 9` by averaging over the eight 7-point
subsets. The known value is 19; the bound `E_{≤k} ≥ 3 C(k + 2, 2)` in
`crossings = −42 + 5 E_{≤0} + 3 E_{≤1} + E_{≤2}` (for `n = 8`) also gives
only 18. -/
theorem crossings_eight_ge_eighteen (x : Fin 8 → Point2D) (hx : NoThreeCollinear x) :
    18 ≤ crossings x := by
  have := crossings_lower_succ (n := 7) (c := 9) crossings_seven_ge_nine x hx
  omega

/-- **`k`-edges for eight points**: `crossings = −42 + 9 e₀ + 4 e₁ + e₂`. -/
theorem crossings_eight_eq (x : Fin 8 → Point2D) (hx : NoThreeCollinear x) :
    crossings x + 42 = 9 * ek x 0 + 4 * ek x 1 + ek x 2 := by
  have hid := crossings_add_sum_ek hx
  have hsum := sum_ek hx
  have e4 := ek_eq_zero_of_lt hx (k := 4) (by norm_num)
  have e5 := ek_eq_zero_of_lt hx (k := 5) (by norm_num)
  have e6 := ek_eq_zero_of_lt hx (k := 6) (by norm_num)
  have e7 := ek_eq_zero_of_lt hx (k := 7) (by norm_num)
  have c84 : Nat.choose 8 4 = 70 := by decide
  have c82 : Nat.choose 8 2 = 28 := by decide
  simp only [sum_range_succ, sum_range_zero] at hid hsum
  norm_num at hid hsum
  omega

end ComputationalGeometry
