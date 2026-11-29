import LeanComputationalGeometry.Extremal.Crossing
import LeanComputationalGeometry.Extremal.TriangulationFaces

/-!
# k-edges of a planar point set

For points `x : Fin n → Point2D` and indices `i ≠ j`, `leftCount x i j` is the
number of points strictly to the left of the directed line from `x i` to
`x j` (`0 < orient`). In general position (`NoThreeCollinear`) the two sides of
the line through `x i`, `x j` hold `n − 2` points together
(`leftCount_add_leftCount`). The undirected edge `{i, j}` (listed once, as
`i < j`) is a `k`-edge when its smaller side holds exactly `k` points
(`edgeLevel`); `ek x k` counts the `k`-edges and `ekLe x k` the `≤ k`-edges.
A `k`-edge has `2k ≤ n − 2` (`two_mul_edgeLevel_le`); for even `n` the
`(n − 2)/2`-edges are the halving edges, for odd `n` the `(n − 3)/2`-edges
are the near-halving ones.

- The numbers `ek` depend only on the orientations, and do not change when
  all orientations flip sign (a reflection), nor under a relabelling of the
  points (`ek_comp_equiv`, `ek_of_orient_iff`, `ek_of_orient_iff_neg`).
- `crossings_add_sum_ek`: in general position,
  `crossings + Σₖ k (n − 2 − k) e_k = 3 C(n, 4)`. Each pair of points on the
  two sides of an edge makes a 4-point subset; a subset in convex position is
  made this way twice (by its diagonals), any other subset three times (by
  the three edges at its inner point).
-/

namespace ComputationalGeometry

open Point2D Finset

variable {n : ℕ}

/-- The number of points strictly to the left of the directed line from
`x i` to `x j`. -/
noncomputable def leftCount (x : Fin n → Point2D) (i j : Fin n) : ℕ := by
  classical
  exact (univ.filter fun k => 0 < orient (x i) (x j) (x k)).card

/-- The level of the edge `{i, j}`: the number of points on its smaller side. -/
noncomputable def edgeLevel (x : Fin n → Point2D) (i j : Fin n) : ℕ :=
  min (leftCount x i j) (leftCount x j i)

/-- The `k`-edges, each listed once as `(i, j)` with `i < j`. -/
noncomputable def kEdges (x : Fin n → Point2D) (k : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun e => e.1 < e.2 ∧ edgeLevel x e.1 e.2 = k

/-- The number `e_k` of `k`-edges. -/
noncomputable def ek (x : Fin n → Point2D) (k : ℕ) : ℕ := (kEdges x k).card

/-- The number `E_{≤k}` of `≤ k`-edges. -/
noncomputable def ekLe (x : Fin n → Point2D) (k : ℕ) : ℕ := ∑ j ∈ range (k + 1), ek x j

theorem mem_kEdges {x : Fin n → Point2D} {k : ℕ} {e : Fin n × Fin n} :
    e ∈ kEdges x k ↔ e.1 < e.2 ∧ edgeLevel x e.1 e.2 = k := by
  classical
  simp [kEdges]

theorem edgeLevel_comm (x : Fin n → Point2D) (i j : Fin n) : edgeLevel x i j = edgeLevel x j i :=
  min_comm _ _

/-- The right side of `i → j` is the left side of `j → i`. -/
theorem leftCount_swap (x : Fin n → Point2D) (i j : Fin n) :
    leftCount x j i = (univ.filter fun k => orient (x i) (x j) (x k) < 0).card := by
  classical
  unfold leftCount
  congr 1; ext k
  simp only [mem_filter, mem_univ, true_and]
  rw [orient_swap₁₂]; constructor <;> intro h <;> linarith

/-- **The two sides hold all other points.** -/
theorem leftCount_add_leftCount {x : Fin n → Point2D} (hx : NoThreeCollinear x) {i j : Fin n}
    (hij : i ≠ j) : leftCount x i j + leftCount x j i = n - 2 := by
  classical
  rw [leftCount_swap x i j]
  unfold leftCount
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun k _ h₁ h₂ => by linarith)]
  have : (univ.filter fun k => 0 < orient (x i) (x j) (x k)) ∪
      (univ.filter fun k => orient (x i) (x j) (x k) < 0) = (univ.erase i).erase j := by
    ext k
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro (h | h)
      · refine ⟨fun e => ?_, fun e => ?_, trivial⟩ <;> subst e <;> simp at h
      · refine ⟨fun e => ?_, fun e => ?_, trivial⟩ <;> subst e <;> simp at h
    · rintro ⟨hj, hi, -⟩
      exact lt_or_gt_of_ne (hx i j k hij (Ne.symm hi) (Ne.symm hj)) |>.symm
  rw [this, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  omega

theorem two_mul_edgeLevel_le {x : Fin n → Point2D} (hx : NoThreeCollinear x) {i j : Fin n}
    (hij : i ≠ j) : 2 * edgeLevel x i j ≤ n - 2 := by
  have := leftCount_add_leftCount hx hij
  unfold edgeLevel; omega

/-- The product of the two sides is `k (n − 2 − k)` for a `k`-edge. -/
theorem leftCount_mul_leftCount {x : Fin n → Point2D} (hx : NoThreeCollinear x) {i j : Fin n}
    (hij : i ≠ j) :
    leftCount x i j * leftCount x j i = edgeLevel x i j * (n - 2 - edgeLevel x i j) := by
  have h := leftCount_add_leftCount hx hij
  unfold edgeLevel
  rcases le_total (leftCount x i j) (leftCount x j i) with h' | h'
  · rw [min_eq_left h', show n - 2 - leftCount x i j = leftCount x j i by omega]
  · rw [min_eq_right h', show n - 2 - leftCount x j i = leftCount x i j by omega, mul_comm]

/-- The `k`-edges for `k < n` partition the `C(n, 2)` pairs. -/
theorem sum_ek {x : Fin n → Point2D} (hx : NoThreeCollinear x) :
    ∑ k ∈ range n, ek x k = n.choose 2 := by
  classical
  have hpairs : (univ.filter fun e : Fin n × Fin n => e.1 < e.2).card = n.choose 2 := by
    have hc : (powersetCard 2 (univ : Finset (Fin n))).card = n.choose 2 := by simp
    rw [← hc]
    refine card_bij (fun e _ => {e.1, e.2}) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      simp [mem_powersetCard, card_pair he.ne]
    · intro e he e' he' h
      simp only [mem_filter, mem_univ, true_and] at he he'
      have h1 : e.1 ∈ ({e'.1, e'.2} : Finset _) := h ▸ (by simp)
      have h2 : e.2 ∈ ({e'.1, e'.2} : Finset _) := h ▸ (by simp)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) he.ne
      · exact Prod.ext h1 h2
      · rw [h1, h2] at he; exact absurd (he.trans he') (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) he.ne
    · intro s hs
      rw [mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), by simp [h], rfl⟩
      · exact ⟨(b, a), by simp [h], pair_comm _ _⟩
  have hdisj : (range n : Set ℕ).PairwiseDisjoint (kEdges x) := by
    intro k _ k' _ hkk'
    rw [Function.onFun, disjoint_left]
    intro e he he'
    exact hkk' ((mem_kEdges.mp he).2.symm.trans (mem_kEdges.mp he').2)
  rw [← hpairs, show ∑ k ∈ range n, ek x k = ((range n).biUnion (kEdges x)).card from
    (card_biUnion hdisj).symm]
  · congr 1; ext e
    simp only [mem_biUnion, mem_range, mem_kEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, -, h, -⟩; exact h
    · intro h
      refine ⟨edgeLevel x e.1 e.2, ?_, h, rfl⟩
      have := two_mul_edgeLevel_le hx h.ne
      have : 2 ≤ n := by have := e.2.isLt; have := e.1.isLt; omega
      omega

/-! ## Invariance -/

/-- `e_k` counts each `k`-edge from both ends. -/
theorem two_mul_ek (x : Fin n → Point2D) (k : ℕ) :
    2 * ek x k = (univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ edgeLevel x e.1 e.2 = k).card := by
  classical
  have : (univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ edgeLevel x e.1 e.2 = k) =
      kEdges x k ∪ (kEdges x k).image Prod.swap := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_kEdges]
    constructor
    · rintro ⟨hne, hk⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, hk⟩
      · exact Or.inr ⟨e.swap, ⟨h, by rw [edgeLevel_comm]; exact hk⟩, Prod.swap_swap e⟩
    · rintro (⟨h, hk⟩ | ⟨e', ⟨h, hk⟩, rfl⟩)
      · exact ⟨h.ne, hk⟩
      · exact ⟨h.ne', by rw [Prod.fst_swap, Prod.snd_swap, edgeLevel_comm]; exact hk⟩
  rw [this, card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, ek]
  · ring
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨e', he'', rfl⟩ := mem_image.mp he'
    exact absurd ((mem_kEdges.mp he).1.trans (mem_kEdges.mp he'').1) (lt_irrefl _)

/-- `leftCount` is read off the orientations. -/
theorem leftCount_of_orient_iff {x y : Fin n → Point2D}
    (h : ∀ i j k, 0 < orient (y i) (y j) (y k) ↔ 0 < orient (x i) (x j) (x k)) (i j : Fin n) :
    leftCount y i j = leftCount x i j := by
  classical
  unfold leftCount; congr 1; ext k; simp [h]

theorem ek_of_orient_iff {x y : Fin n → Point2D}
    (h : ∀ i j k, 0 < orient (y i) (y j) (y k) ↔ 0 < orient (x i) (x j) (x k)) (k : ℕ) :
    ek y k = ek x k := by
  classical
  unfold ek kEdges edgeLevel
  simp only [leftCount_of_orient_iff h]

/-- A reflection (all orientations change sign) keeps the levels. -/
theorem ek_of_orient_iff_neg {x y : Fin n → Point2D}
    (h : ∀ i j k, 0 < orient (y i) (y j) (y k) ↔ orient (x i) (x j) (x k) < 0) (k : ℕ) :
    ek y k = ek x k := by
  classical
  have hl : ∀ i j, leftCount y i j = leftCount x j i := fun i j => by
    rw [leftCount_swap x]; unfold leftCount; congr 1; ext l; simp [h]
  unfold ek kEdges edgeLevel
  simp only [hl, min_comm]

/-- Relabelling the points keeps `e_k`. -/
theorem ek_comp_equiv (x : Fin n → Point2D) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ek (x ∘ σ) k = ek x k := by
  classical
  have hl : ∀ i j, leftCount (x ∘ σ) i j = leftCount x (σ i) (σ j) := fun i j => by
    unfold leftCount
    rw [← card_map σ.toEmbedding]
    congr 1; ext l
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply, Function.comp]
    exact ⟨fun ⟨m, hm, e⟩ => e ▸ hm, fun hl => ⟨σ.symm l, by simpa using hl, by simp⟩⟩
  have hle : ∀ i j, edgeLevel (x ∘ σ) i j = edgeLevel x (σ i) (σ j) := fun i j => by
    unfold edgeLevel; rw [hl, hl]
  have := two_mul_ek (x ∘ σ) k
  have h2 := two_mul_ek x k
  have hc : (univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ edgeLevel (x ∘ σ) e.1 e.2 = k).card =
      (univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ edgeLevel x e.1 e.2 = k).card := by
    refine card_bij (fun e _ => (σ e.1, σ e.2)) ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he ⊢
      rw [hle] at he
      exact ⟨mem_univ _, σ.injective.ne he.2.1, he.2.2⟩
    · intro e _ e' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (σ.injective h.1) (σ.injective h.2)
    · intro e he
      refine ⟨(σ.symm e.1, σ.symm e.2), ?_, by simp⟩
      rw [mem_filter] at he ⊢
      refine ⟨mem_univ _, σ.symm.injective.ne he.2.1, ?_⟩
      rw [hle]; simpa using he.2.2
  omega

/-- A linear map of determinant `δ ≠ 0` (an affine map, with a translation)
keeps `e_k`. -/
theorem ek_affine (x : Fin n → Point2D) {m₀₀ m₀₁ m₁₀ m₁₁ : ℝ} (hδ : m₀₀ * m₁₁ - m₀₁ * m₁₀ ≠ 0)
    (v : Point2D) (k : ℕ) : ek (fun i => matMap m₀₀ m₀₁ m₁₀ m₁₁ (x i) + v) k = ek x k := by
  rcases lt_or_gt_of_ne hδ with h | h
  · refine ek_of_orient_iff_neg (fun i j l => ?_) k
    rw [orient_add_vec, orient_linear_map]
    constructor
    · intro h'; by_contra h''; push Not at h''; nlinarith
    · intro h'; nlinarith
  · refine ek_of_orient_iff (fun i j l => ?_) k
    rw [orient_add_vec, orient_linear_map]
    constructor
    · intro h'; by_contra h''; push Not at h''; nlinarith
    · intro h'; positivity

/-! ## k-edges and crossings -/

/-- `convexPosition4_iff` with the crossings written as sign products of the
four orientations `abc`, `abd`, `acd`, `bcd`. -/
theorem convexPosition4_iff_products {a b c d : Point2D} (h₁ : orient a b c ≠ 0)
    (h₂ : orient a b d ≠ 0) (h₃ : orient a c d ≠ 0) (h₄ : orient b c d ≠ 0) :
    ConvexPosition4 a b c d ↔
      (orient a b c * orient a b d < 0 ∧ orient a c d * orient b c d < 0) ∨
      (-orient a b c * orient a c d < 0 ∧ orient a b d * -orient b c d < 0) ∨
      (-orient a b d * -orient a c d < 0 ∧ orient a b c * orient b c d < 0) := by
  have e_cda : orient c d a = orient a c d := by simp only [orient_def]; ring
  have e_cdb : orient c d b = orient b c d := by simp only [orient_def]; ring
  have e_acb : orient a c b = -orient a b c := by simp only [orient_def]; ring
  have e_bda : orient b d a = orient a b d := by simp only [orient_def]; ring
  have e_bdc : orient b d c = -orient b c d := by simp only [orient_def]; ring
  have e_adb : orient a d b = -orient a b d := by simp only [orient_def]; ring
  have e_adc : orient a d c = -orient a c d := by simp only [orient_def]; ring
  have e_bca : orient b c a = orient a b c := by simp only [orient_def]; ring
  have n : ∀ {t : ℝ}, t ≠ 0 → -t ≠ 0 := fun h => neg_ne_zero.mpr h
  rw [(convexPosition4_iff h₁ h₂ h₃ h₄).1,
    intersects_seg_iff h₁ h₂ (by rw [e_cda]; exact h₃) (by rw [e_cdb]; exact h₄),
    intersects_seg_iff (by rw [e_acb]; exact n h₁) h₃ (by rw [e_bda]; exact h₂)
      (by rw [e_bdc]; exact n h₄),
    intersects_seg_iff (by rw [e_adb]; exact n h₂) (by rw [e_adc]; exact n h₃)
      (by rw [e_bca]; exact h₁) h₄,
    e_cda, e_cdb, e_acb, e_bda, e_bdc, e_adb, e_adc, e_bca]

/-- **Separations of four points, by signs.** For the twelve ways to pick an
edge `ij` of four points in general position and put the other two on its
left and right, with `s₁ … s₄` the orientations `abc, abd, acd, bcd`: the
number of ways that work plus one if the points are in convex position is
`3`. -/
theorem sep_count {s₁ s₂ s₃ s₄ : ℝ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (h₃ : s₃ ≠ 0) (h₄ : s₄ ≠ 0)
    (rel : s₄ - s₃ + s₂ - s₁ = 0) :
    (if 0 < s₁ ∧ 0 < -s₂ then 1 else 0) + (if 0 < s₂ ∧ 0 < -s₁ then 1 else 0) +
      (if 0 < -s₁ ∧ 0 < -s₃ then 1 else 0) + (if 0 < s₃ ∧ 0 < s₁ then 1 else 0) +
      (if 0 < -s₂ ∧ 0 < s₃ then 1 else 0) + (if 0 < -s₃ ∧ 0 < s₂ then 1 else 0) +
      (if 0 < s₁ ∧ 0 < -s₄ then 1 else 0) + (if 0 < s₄ ∧ 0 < -s₁ then 1 else 0) +
      (if 0 < s₂ ∧ 0 < s₄ then 1 else 0) + (if 0 < -s₄ ∧ 0 < -s₂ then 1 else 0) +
      (if 0 < s₃ ∧ 0 < -s₄ then 1 else 0) + (if 0 < s₄ ∧ 0 < -s₃ then 1 else 0) +
      (if (s₁ * s₂ < 0 ∧ s₃ * s₄ < 0) ∨ (-s₁ * s₃ < 0 ∧ s₂ * -s₄ < 0) ∨
          (-s₂ * -s₃ < 0 ∧ s₁ * s₄ < 0) then 1 else 0) = (3 : ℕ) := by
  rcases lt_or_gt_of_ne h₁ with k₁ | k₁ <;> rcases lt_or_gt_of_ne h₂ with k₂ | k₂ <;>
    rcases lt_or_gt_of_ne h₃ with k₃ | k₃ <;> rcases lt_or_gt_of_ne h₄ with k₄ | k₄ <;>
    simp [mul_neg_iff, mul_pos_iff, k₁, k₂, k₃, k₄, not_lt.mpr k₁.le, not_lt.mpr k₂.le,
      not_lt.mpr k₃.le, not_lt.mpr k₄.le] <;> linarith

/-- The increasing quadruples of indices. -/
def sortedQuads (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  univ.filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2

theorem mem_sortedQuads {q : Fin n × Fin n × Fin n × Fin n} :
    q ∈ sortedQuads n ↔ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  simp [sortedQuads]

/-- The entries of a quadruple. -/
def ent (q : Fin n × Fin n × Fin n × Fin n) : Finset (Fin n) := {q.1, q.2.1, q.2.2.1, q.2.2.2}

/-- An increasing quadruple is determined by its entries. -/
theorem sorted_eq {a b c d a' b' c' d' : Fin n} (h₁ : a < b) (h₂ : b < c) (h₃ : c < d)
    (h₁' : a' < b') (h₂' : b' < c') (h₃' : c' < d') (ha : a' ∈ ({a, b, c, d} : Finset (Fin n)))
    (hb : b' ∈ ({a, b, c, d} : Finset (Fin n))) (hc : c' ∈ ({a, b, c, d} : Finset (Fin n)))
    (hd : d' ∈ ({a, b, c, d} : Finset (Fin n))) : (a', b', c', d') = (a, b, c, d) := by
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  rw [Fin.lt_def] at h₁ h₂ h₃ h₁' h₂' h₃'
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
    first | rfl | omega

/-- There are `C(n, 4)` increasing quadruples. -/
theorem card_sortedQuads : (sortedQuads n).card = n.choose 4 := by
  classical
  have hc : (powersetCard 4 (univ : Finset (Fin n))).card = n.choose 4 := by simp
  rw [← hc]
  refine card_bij (fun q _ => ent q) ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨h1, h2, h3⟩ := mem_sortedQuads.mp hq
    simp only at h1 h2 h3
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    simp only [ent]
    rw [card_insert_of_notMem (by simp [h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans h3)).ne]),
      card_insert_of_notMem (by simp [h2.ne, (h2.trans h3).ne]), card_pair h3.ne]
  · rintro ⟨a, b, c, d⟩ hq ⟨a', b', c', d'⟩ hq' h
    obtain ⟨h1, h2, h3⟩ := mem_sortedQuads.mp hq
    obtain ⟨h1', h2', h3'⟩ := mem_sortedQuads.mp hq'
    simp only [ent] at h h1 h2 h3 h1' h2' h3'
    exact (sorted_eq h1 h2 h3 h1' h2' h3' (h ▸ by simp) (h ▸ by simp) (h ▸ by simp)
      (h ▸ by simp)).symm
  · intro s hs
    rw [mem_powersetCard] at hs
    set e := s.orderEmbOfFin hs.2
    have hm : ∀ m, e m ∈ s := fun m => s.orderEmbOfFin_mem hs.2 m
    refine ⟨(e 0, e 1, e 2, e 3), mem_sortedQuads.mpr ⟨e.strictMono (by decide),
      e.strictMono (by decide), e.strictMono (by decide)⟩, ?_⟩
    have hsub : ent (e 0, e 1, e 2, e 3) ⊆ s := by
      intro y hy; simp only [ent, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact hm _
    refine eq_of_subset_of_card_le hsub ?_
    rw [hs.2]
    simp only [ent]
    have i01 := e.strictMono (show (0 : Fin 4) < 1 by decide)
    have i12 := e.strictMono (show (1 : Fin 4) < 2 by decide)
    have i23 := e.strictMono (show (2 : Fin 4) < 3 by decide)
    rw [card_insert_of_notMem (by simp [i01.ne, (i01.trans i12).ne, (i01.trans (i12.trans i23)).ne]),
      card_insert_of_notMem (by simp [i12.ne, (i12.trans i23).ne]), card_pair i23.ne]

/-- The twelve ways to choose, from an increasing quadruple, an edge `i < j`
and an order of the other two. -/
def cand (q : Fin n × Fin n × Fin n × Fin n) : Fin 12 → Fin n × Fin n × Fin n × Fin n :=
  ![(q.1, q.2.1, q.2.2.1, q.2.2.2), (q.1, q.2.1, q.2.2.2, q.2.2.1),
    (q.1, q.2.2.1, q.2.1, q.2.2.2), (q.1, q.2.2.1, q.2.2.2, q.2.1),
    (q.1, q.2.2.2, q.2.1, q.2.2.1), (q.1, q.2.2.2, q.2.2.1, q.2.1),
    (q.2.1, q.2.2.1, q.1, q.2.2.2), (q.2.1, q.2.2.1, q.2.2.2, q.1),
    (q.2.1, q.2.2.2, q.1, q.2.2.1), (q.2.1, q.2.2.2, q.2.2.1, q.1),
    (q.2.2.1, q.2.2.2, q.1, q.2.1), (q.2.2.1, q.2.2.2, q.2.1, q.1)]

theorem ent_cand (q : Fin n × Fin n × Fin n × Fin n) (m : Fin 12) : ent (cand q m) = ent q := by
  fin_cases m <;> ext y <;> simp [cand, ent] <;> tauto

theorem cand_injective {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ sortedQuads n) :
    Function.Injective (cand q) := by
  obtain ⟨⟨a, b, c, d⟩, rfl⟩ : ∃ r, r = q := ⟨q, rfl⟩
  obtain ⟨h1, h2, h3⟩ := mem_sortedQuads.mp hq
  simp only at h1 h2 h3
  have h13 := h1.trans h2; have h14 := h13.trans h3; have h24 := h2.trans h3
  intro m m' h
  fin_cases m <;> fin_cases m' <;>
    simp [cand, h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne', h13.ne, h13.ne', h14.ne, h14.ne',
      h24.ne, h24.ne'] at h ⊢

/-- Every arrangement of four distinct indices with `i < j` first is one of
the twelve of its increasing quadruple. -/
theorem exists_cand (g : Fin 4 → Fin n) (hg : StrictMono g) (mi mj mk ml : Fin 4)
    (hij : g mi < g mj) (hki : mk ≠ mi) (hkj : mk ≠ mj) (hli : ml ≠ mi) (hlj : ml ≠ mj)
    (hkl : mk ≠ ml) : ∃ m, cand (g 0, g 1, g 2, g 3) m = (g mi, g mj, g mk, g ml) := by
  have hlt := hg.lt_iff_lt.mp hij
  fin_cases mi <;> fin_cases mj <;> fin_cases mk <;> fin_cases ml <;>
    first
    | exact absurd rfl hki | exact absurd rfl hkj | exact absurd rfl hli | exact absurd rfl hlj
    | exact absurd rfl hkl | exact absurd hlt (by decide)
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
    | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩

/-- The arrangements `(i, j, k, l)`, `i < j`, with `k` left of `i → j` and
`l` left of `j → i` (that is, right of `i → j`). -/
noncomputable def sepTuples (x : Fin n → Point2D) : Finset (Fin n × Fin n × Fin n × Fin n) := by
  classical
  exact univ.filter fun t => t.1 < t.2.1 ∧ 0 < orient (x t.1) (x t.2.1) (x t.2.2.1) ∧
    0 < orient (x t.2.1) (x t.1) (x t.2.2.2)

theorem mem_sepTuples {x : Fin n → Point2D} {t : Fin n × Fin n × Fin n × Fin n} :
    t ∈ sepTuples x ↔ t.1 < t.2.1 ∧ 0 < orient (x t.1) (x t.2.1) (x t.2.2.1) ∧
      0 < orient (x t.2.1) (x t.1) (x t.2.2.2) := by
  classical
  simp [sepTuples]

/-- Counting by edges: `Σ_{i<j} L(i,j) · R(i,j)`. -/
theorem card_sepTuples (x : Fin n → Point2D) :
    (sepTuples x).card = ∑ e ∈ univ.filter (fun e : Fin n × Fin n => e.1 < e.2),
      leftCount x e.1 e.2 * leftCount x e.2 e.1 := by
  classical
  let emb : Fin n × Fin n → (Fin n × Fin n) ↪ Fin n × Fin n × Fin n × Fin n :=
    fun e => ⟨fun kl => (e.1, e.2, kl.1, kl.2),
      fun kl kl' h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2.1 h.2.2.2⟩
  have : sepTuples x = (univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).biUnion fun e =>
      (((univ.filter fun k => 0 < orient (x e.1) (x e.2) (x k)) ×ˢ
        (univ.filter fun l => 0 < orient (x e.2) (x e.1) (x l)))).map (emb e) := by
    ext ⟨i, j, k, l⟩
    simp only [mem_sepTuples, mem_biUnion, mem_filter, mem_univ, true_and, mem_map, mem_product,
      emb]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(i, j), h1, (k, l), ⟨h2, h3⟩, rfl⟩
    · rintro ⟨e, he, kl, ⟨h2, h3⟩, h⟩
      try simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨he, h2, h3⟩
  rw [this, card_biUnion]
  · refine sum_congr rfl fun e _ => ?_
    rw [card_map, card_product]
    rfl
  · intro e _ e' _ hne
    rw [Function.onFun, disjoint_left]
    intro t ht ht'
    simp only [mem_map, emb] at ht ht'
    obtain ⟨_, -, rfl⟩ := ht
    obtain ⟨_, -, h'⟩ := ht'
    try simp only [Prod.mk.injEq] at h'
    exact hne (Prod.ext (congrArg Prod.fst h').symm (congrArg (fun t => t.2.1) h').symm)

/-- Counting by quadruples: the arrangements of an increasing quadruple. -/
theorem sepTuples_eq_biUnion (x : Fin n → Point2D) :
    sepTuples x = (sortedQuads n).biUnion fun q => sepTuples x ∩ univ.image (cand q) := by
  classical
  ext t
  simp only [mem_biUnion, mem_inter]
  refine ⟨fun ht => ?_, fun ⟨_, _, ht, _⟩ => ht⟩
  obtain ⟨i, j, k, l⟩ := t
  obtain ⟨hij, hk, hl⟩ := mem_sepTuples.mp ht
  simp only at hij hk hl
  have hki : k ≠ i := fun h => by rw [h] at hk; simp at hk
  have hkj : k ≠ j := fun h => by rw [h] at hk; simp at hk
  have hli : l ≠ i := fun h => by rw [h] at hl; simp at hl
  have hlj : l ≠ j := fun h => by rw [h] at hl; simp at hl
  have hkl : k ≠ l := fun h => by
    rw [h, orient_swap₁₂] at hk; linarith
  set s : Finset (Fin n) := {i, j, k, l}
  have hs : s.card = 4 := by
    simp only [s]
    rw [card_insert_of_notMem (by simp [hij.ne, hki.symm, hli.symm]),
      card_insert_of_notMem (by simp [hkj.symm, hlj.symm]), card_pair hkl]
  set e := s.orderEmbOfFin hs
  have hmem : ∀ y ∈ s, ∃ m, e m = y := fun y hy => by
    have hy' : y ∈ (s : Set (Fin n)) := hy
    rw [← s.range_orderEmbOfFin hs] at hy'; exact hy'
  obtain ⟨mi, hmi⟩ := hmem i (by simp [s])
  obtain ⟨mj, hmj⟩ := hmem j (by simp [s])
  obtain ⟨mk, hmk⟩ := hmem k (by simp [s])
  obtain ⟨ml, hml⟩ := hmem l (by simp [s])
  refine ⟨(e 0, e 1, e 2, e 3), mem_sortedQuads.mpr ⟨e.strictMono (by decide),
    e.strictMono (by decide), e.strictMono (by decide)⟩, ht, ?_⟩
  rw [mem_image]
  rw [← hmi, ← hmj] at hij
  obtain ⟨m, hm⟩ := exists_cand (fun m => e m) e.strictMono mi mj mk ml hij
    (fun h => hki (by rw [← hmk, ← hmi, h])) (fun h => hkj (by rw [← hmk, ← hmj, h]))
    (fun h => hli (by rw [← hml, ← hmi, h])) (fun h => hlj (by rw [← hml, ← hmj, h]))
    (fun h => hkl (by rw [← hmk, ← hml, h]))
  exact ⟨m, mem_univ _, by rw [hm, hmi, hmj, hmk, hml]⟩

theorem disjoint_cand {q q' : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ sortedQuads n)
    (hq' : q' ∈ sortedQuads n) (hne : q ≠ q') :
    Disjoint (univ.image (cand q)) (univ.image (cand q')) := by
  classical
  rw [disjoint_left]
  intro t ht ht'
  obtain ⟨m, -, rfl⟩ := mem_image.mp ht
  obtain ⟨m', -, h⟩ := mem_image.mp ht'
  have he : ent q' = ent q := by rw [← ent_cand q' m', h, ent_cand]
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := q'
  obtain ⟨h1, h2, h3⟩ := mem_sortedQuads.mp hq
  obtain ⟨h1', h2', h3'⟩ := mem_sortedQuads.mp hq'
  simp only [ent] at he h1 h2 h3 h1' h2' h3'
  exact hne (sorted_eq h1 h2 h3 h1' h2' h3' (he ▸ by simp) (he ▸ by simp) (he ▸ by simp)
    (he ▸ by simp)).symm

open Classical in
/-- The twelve separations of four points `A B C D` plus convex position make
three. -/
theorem sep_count_points {A B C D : Point2D} (h₁ : orient A B C ≠ 0) (h₂ : orient A B D ≠ 0)
    (h₃ : orient A C D ≠ 0) (h₄ : orient B C D ≠ 0) :
    (if 0 < orient A B C ∧ 0 < orient B A D then 1 else 0) +
      (if 0 < orient A B D ∧ 0 < orient B A C then 1 else 0) +
      (if 0 < orient A C B ∧ 0 < orient C A D then 1 else 0) +
      (if 0 < orient A C D ∧ 0 < orient C A B then 1 else 0) +
      (if 0 < orient A D B ∧ 0 < orient D A C then 1 else 0) +
      (if 0 < orient A D C ∧ 0 < orient D A B then 1 else 0) +
      (if 0 < orient B C A ∧ 0 < orient C B D then 1 else 0) +
      (if 0 < orient B C D ∧ 0 < orient C B A then 1 else 0) +
      (if 0 < orient B D A ∧ 0 < orient D B C then 1 else 0) +
      (if 0 < orient B D C ∧ 0 < orient D B A then 1 else 0) +
      (if 0 < orient C D A ∧ 0 < orient D C B then 1 else 0) +
      (if 0 < orient C D B ∧ 0 < orient D C A then 1 else 0) +
      (if ConvexPosition4 A B C D then 1 else 0) = (3 : ℕ) := by
  have r : ∀ {u v : ℝ}, u = v → (0 < u ↔ 0 < v) := fun h => by rw [h]
  have e1 : orient B A D = -orient A B D := by simp only [orient_def]; ring
  have e2 : orient B A C = -orient A B C := by simp only [orient_def]; ring
  have e3 : orient A C B = -orient A B C := by simp only [orient_def]; ring
  have e4 : orient C A D = -orient A C D := by simp only [orient_def]; ring
  have e5 : orient C A B = orient A B C := by simp only [orient_def]; ring
  have e6 : orient A D B = -orient A B D := by simp only [orient_def]; ring
  have e7 : orient D A C = orient A C D := by simp only [orient_def]; ring
  have e8 : orient A D C = -orient A C D := by simp only [orient_def]; ring
  have e9 : orient D A B = orient A B D := by simp only [orient_def]; ring
  have e10 : orient B C A = orient A B C := by simp only [orient_def]; ring
  have e11 : orient C B D = -orient B C D := by simp only [orient_def]; ring
  have e12 : orient C B A = -orient A B C := by simp only [orient_def]; ring
  have e13 : orient B D A = orient A B D := by simp only [orient_def]; ring
  have e14 : orient D B C = orient B C D := by simp only [orient_def]; ring
  have e15 : orient B D C = -orient B C D := by simp only [orient_def]; ring
  have e16 : orient D B A = -orient A B D := by simp only [orient_def]; ring
  have e17 : orient C D A = orient A C D := by simp only [orient_def]; ring
  have e18 : orient D C B = -orient B C D := by simp only [orient_def]; ring
  have e19 : orient C D B = orient B C D := by simp only [orient_def]; ring
  have e20 : orient D C A = -orient A C D := by simp only [orient_def]; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]
  simp only [propext (convexPosition4_iff_products h₁ h₂ h₃ h₄)]
  exact sep_count h₁ h₂ h₃ h₄ (orient_four A B C D)

open Classical in
/-- **Each 4-point subset is made `3 − [convex]` times.** -/
theorem card_sep_quad {x : Fin n → Point2D} (hx : NoThreeCollinear x)
    {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ sortedQuads n) :
    (sepTuples x ∩ univ.image (cand q)).card +
      (if ConvexPosition4 (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2) then 1 else 0) = 3 := by
  classical
  have hinj := cand_injective hq
  obtain ⟨⟨a, b, c, d⟩, rfl⟩ : ∃ r, r = q := ⟨q, rfl⟩
  obtain ⟨h1, h2, h3⟩ := mem_sortedQuads.mp hq
  simp only at h1 h2 h3 ⊢
  have h13 := h1.trans h2; have h14 := h13.trans h3; have h24 := h2.trans h3
  have hcard : (sepTuples x ∩ univ.image (cand (a, b, c, d))).card =
      ∑ m : Fin 12, if cand (a, b, c, d) m ∈ sepTuples x then 1 else 0 := by
    rw [inter_comm, ← filter_mem_eq_inter, filter_image, card_image_of_injective _ hinj,
      card_filter]
  rw [hcard]
  have key := sep_count_points (hx a b c h1.ne h13.ne h2.ne) (hx a b d h1.ne h14.ne h24.ne)
    (hx a c d h13.ne h14.ne h3.ne) (hx b c d h2.ne h24.ne h3.ne)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, mem_sepTuples, cand, Matrix.cons_val,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h1, h2, h3, h13, h14, h24, true_and, add_zero, Fin.reduceSucc]
  omega

/-- **k-edges and crossings.** For `n` points in general position,
`crossings + Σₖ k (n − 2 − k) e_k = 3 C(n, 4)`. -/
theorem crossings_add_sum_ek {x : Fin n → Point2D} (hx : NoThreeCollinear x) :
    crossings x + ∑ k ∈ range n, k * (n - 2 - k) * ek x k = 3 * n.choose 4 := by
  classical
  -- edges: `Σ L R = Σ k (n − 2 − k) e_k`
  have hedge : (sepTuples x).card = ∑ k ∈ range n, k * (n - 2 - k) * ek x k := by
    rw [card_sepTuples]
    rw [← sum_fiberwise_of_maps_to (g := fun e : Fin n × Fin n => edgeLevel x e.1 e.2)
      (t := range n)]
    · refine sum_congr rfl fun k _ => ?_
      rw [ek, kEdges, ← filter_filter]
      rw [sum_congr rfl (g := fun _ => k * (n - 2 - k)) fun e he => by
        rw [mem_filter, mem_filter] at he
        rw [leftCount_mul_leftCount hx he.1.2.ne, he.2]]
      rw [sum_const, smul_eq_mul, mul_comm]
    · intro e he
      rw [mem_filter] at he
      have := two_mul_edgeLevel_le hx he.2.ne
      have : 2 ≤ n := by have := e.2.isLt; have := e.1.isLt; omega
      rw [mem_range]; omega
  -- quadruples: `Σ_q (3 − [convex q])`
  have hquad : (sepTuples x).card + crossings x = 3 * n.choose 4 := by
    rw [sepTuples_eq_biUnion x, card_biUnion (fun q hq q' hq' hne => by
      rw [Function.onFun]
      exact disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right (disjoint_cand hq hq' hne)))]
    rw [crossings_eq_card_convexQuads hx, ← card_sortedQuads, card_eq_sum_ones (sortedQuads n),
      mul_sum, mul_one]
    have hc : (convexQuads x).card = ∑ q ∈ sortedQuads n,
        if ConvexPosition4 (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2) then 1 else 0 := by
      rw [← card_filter]
      congr 1; ext q
      simp [mem_convexQuads, sortedQuads, and_assoc]
    rw [hc, ← sum_add_distrib]
    exact sum_congr rfl fun q hq => card_sep_quad hx hq
  omega

end ComputationalGeometry
