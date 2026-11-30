import LeanComputationalGeometry.Extremal.Area

/-!
# A fan of `n - 2` triangles with disjoint interiors

For `n ≥ 3` points with no three on a line, the triangles from the
lexicographically lowest point `P` to consecutive points in angular order
around `P` have pairwise disjoint interiors (`exists_fan`). The angular order
is the orientation order `0 < orient P q r`: all other points lie in the open
half-plane `LexAfter P` to the right of `P` (or straight above it), where that
order is transitive (`orient_trans`). Nothing about angles or the convex hull
is needed.

With area additivity (`Extremal.Area`), among `n` points of a convex set `K`
some three span a triangle of area at most `volume K / (n - 2)`
(`exists_small_triangle`); degenerate triples, of area 0, are allowed.
-/

namespace ComputationalGeometry

open MeasureTheory Set Point2D

/-- `q` is to the right of `P`, or straight above it: lexicographically after. -/
def LexAfter (P q : Point2D) : Prop := P.x < q.x ∨ (P.x = q.x ∧ P.y < q.y)

/-- The orientation order around `P` is transitive on the half-plane `LexAfter P`. -/
theorem orient_trans {P u v w : Point2D} (hu : LexAfter P u) (hv : LexAfter P v) (hw : LexAfter P w)
    (h₁ : 0 < orient P u v) (h₂ : 0 < orient P v w) : 0 < orient P u w := by
  simp only [orient_def] at *
  set ux := u.x - P.x; set uy := u.y - P.y
  set vx := v.x - P.x; set vy := v.y - P.y
  set wx := w.x - P.x; set wy := w.y - P.y
  have hux : 0 ≤ ux := by rcases hu with h | h <;> [linarith; linarith [h.1]]
  have hwx : 0 ≤ wx := by rcases hw with h | h <;> [linarith; linarith [h.1]]
  have hvx : 0 < vx := by
    rcases hv with h | ⟨h, hy⟩
    · linarith
    · exfalso
      have : vx = 0 := by simp [vx, h]
      have hvy : 0 < vy := by simp only [vy]; linarith
      rw [this] at h₂
      nlinarith
  have key : (ux * wy - uy * wx) * vx = (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx := by
    ring
  by_contra hle
  push Not at hle
  have h0 : (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx ≤ 0 := by
    rw [← key]; exact mul_nonpos_of_nonpos_of_nonneg hle hvx.le
  have hu0 : ux = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  have hw0 : wx = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  have huy : 0 < uy := by
    rcases hu with h | ⟨h, hy⟩
    · simp only [ux] at hu0; linarith
    · simp only [uy]; linarith
  rw [hu0] at h₁
  nlinarith

/-- A point strictly between two rays of `LexAfter P` in the orientation order is in
`LexAfter P` too. -/
theorem lexAfter_of_between {P u v w : Point2D} (hu : LexAfter P u) (hw : LexAfter P w)
    (huw : 0 < orient P u w) (h₁ : 0 < orient P u v) (h₂ : 0 < orient P v w) : LexAfter P v := by
  simp only [orient_def] at *
  set ux := u.x - P.x; set uy := u.y - P.y
  set vx := v.x - P.x; set vy := v.y - P.y
  set wx := w.x - P.x; set wy := w.y - P.y
  have hux : 0 ≤ ux := by rcases hu with h | h <;> [linarith; linarith [h.1]]
  have hwx : 0 ≤ wx := by rcases hw with h | h <;> [linarith; linarith [h.1]]
  have key : (ux * wy - uy * wx) * vx = (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx := by
    ring
  left
  by_contra hle
  push Not at hle
  have hvx : vx ≤ 0 := by simp only [vx]; linarith
  have h0 : (vx * wy - vy * wx) * ux + (ux * vy - uy * vx) * wx ≤ 0 := by
    rw [← key]; exact mul_nonpos_of_nonneg_of_nonpos huw.le hvx
  have hu0 : ux = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  have hw0 : wx = 0 := by nlinarith [mul_nonneg h₂.le hux, mul_nonneg h₁.le hwx]
  rw [hu0, hw0] at huw
  simp at huw

/-- No three of the points are on a line. -/
def NoThreeCollinear {n : ℕ} (x : Fin n → Point2D) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (x i) (x j) (x k) ≠ 0

/-- Some point is lexicographically first: every other point is in its
half-plane `LexAfter`. -/
theorem exists_lexMin {n : ℕ} (hn : 0 < n) (x : Fin n → Point2D) :
    ∃ i, ∀ j, x j ≠ x i → LexAfter (x i) (x j) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => toLex ((x j).x, (x j).y)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, fun j hj => ?_⟩
  have hle := hi j (Finset.mem_univ _)
  have hne : toLex ((x i).x, (x i).y) ≠ toLex ((x j).x, (x j).y) := by
    intro h
    apply hj
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact (Point2D.ext h.1 h.2).symm
  have hlt := lt_of_le_of_ne hle hne
  rw [Prod.Lex.toLex_lt_toLex] at hlt
  exact hlt

theorem distinct_of_noThree {n : ℕ} {x : Fin n → Point2D} (hx : NoThreeCollinear x) (hn : 3 ≤ n)
    {j k : Fin n} (hjk : j ≠ k) : x j ≠ x k := by
  intro h
  obtain ⟨l, hlj, hlk⟩ : ∃ l : Fin n, l ≠ j ∧ l ≠ k := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin n)) ⊆ {j, k} := fun l _ => by
      by_cases hl : l = j
      · simp [hl]
      · simp [hcon l hl]
    have := Finset.card_le_card this
    simp at this
    have := Finset.card_le_two (a := j) (b := k)
    omega
  apply hx j k l hjk hlj.symm hlk.symm
  rw [h]; simp

/-- The triangle on three indexed points. -/
noncomputable def triOf {n : ℕ} (x : Fin n → Point2D) (t : Fin n × Fin n × Fin n) : Triangle :=
  ⟨x t.1, x t.2.1, x t.2.2⟩

section Fan

variable {n : ℕ} (x : Fin n → Point2D) (i₀ : Fin n)

/-- The angular rank of `j` around `x i₀`: how many others come before it. -/
noncomputable def angRank (j : Fin n) : ℕ :=
  ((Finset.univ.erase i₀).filter fun k => 0 < orient (x i₀) (x k) (x j)).card

variable {x i₀}

theorem angRank_lt_angRank (hx : NoThreeCollinear x) (hP : ∀ j, x j ≠ x i₀ → LexAfter (x i₀) (x j))
    (hn : 3 ≤ n) {j k : Fin n} (hj : j ≠ i₀) (hk : k ≠ i₀) (h : 0 < orient (x i₀) (x j) (x k)) :
    angRank x i₀ j < angRank x i₀ k := by
  have inH : ∀ {m}, m ≠ i₀ → LexAfter (x i₀) (x m) := fun hm => hP _ (distinct_of_noThree hx hn hm)
  apply Finset.card_lt_card
  refine ⟨fun m hm => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
    exact ⟨hm.1, orient_trans (inH hm.1) (inH hj) (inH hk) hm.2 h⟩
  · have : j ∈ (Finset.univ.erase i₀).filter fun m => 0 < orient (x i₀) (x m) (x j) :=
      hsub (by simp [hj, h])
    simp at this

theorem angRank_lt (hn : 3 ≤ n) {j : Fin n} (hj : j ≠ i₀) : angRank x i₀ j < n - 1 := by
  have : (Finset.univ.erase i₀).filter (fun k => 0 < orient (x i₀) (x k) (x j)) ⊆
      (Finset.univ.erase i₀).erase j := fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    exact ⟨fun hkj => by subst hkj; simp at hk, hk.1⟩
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (by simp [hj]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at h2
  unfold angRank
  omega

end Fan


/-- **Angular order.** For `n ≥ 3` points with no three on a line there is a
point `x i₀` with all others in its half-plane, and an enumeration `q` of the
others in strictly increasing orientation order around it. -/
theorem exists_angular_order {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ∃ (i₀ : Fin n) (q : ℕ → Fin n), (∀ {m}, m ≠ i₀ → LexAfter (x i₀) (x m)) ∧
      (∀ {a}, a < n - 1 → q a ≠ i₀) ∧
      (∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b))) := by
  obtain ⟨i₀, hP⟩ := exists_lexMin (by omega) x
  have inH : ∀ {m}, m ≠ i₀ → LexAfter (x i₀) (x m) := fun hm => hP _ (distinct_of_noThree hx hn hm)
  set S := Finset.univ.erase i₀ with hS
  have flip : ∀ {j k : Fin n}, orient (x i₀) (x j) (x k) < 0 → 0 < orient (x i₀) (x k) (x j) :=
    fun h => by rw [orient_swap₂₃]; linarith
  have hinj : Set.InjOn (angRank x i₀) S := by
    intro j hj k hk h
    by_contra hne
    have hj' : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hk' : k ≠ i₀ := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne (hx i₀ j k (Ne.symm hj') (Ne.symm hk') hne) with h1 | h1
    · have := angRank_lt_angRank hx hP hn hk' hj' (flip h1); omega
    · have := angRank_lt_angRank hx hP hn hj' hk' h1; omega
  have hsurj : ∀ r < n - 1, ∃ j ∈ S, angRank x i₀ j = r := by
    have := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := Finset.range (n - 1))
      (fun j _ => angRank x i₀ j)
      (fun j hj => Finset.mem_range.mpr (angRank_lt hn (Finset.mem_erase.mp hj).1))
      (fun j k hj hk h => hinj hj hk h) (by simp [hS, Finset.card_erase_of_mem])
    intro r hr
    obtain ⟨j, hj, h⟩ := this r (Finset.mem_range.mpr hr)
    exact ⟨j, hj, h.symm⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  choose! q hqS hqr using hsurj
  have hq0 : ∀ {a}, a < n - 1 → q a ≠ i₀ := fun h => (Finset.mem_erase.mp (hqS _ h)).1
  have hord : ∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b)) := by
    intro a b hab hb
    have hne : q a ≠ q b := fun h => by
      have h1 := hqr a (by omega); have h2 := hqr b hb; rw [h] at h1; omega
    rcases lt_or_gt_of_ne (hx i₀ (q a) (q b) (Ne.symm (hq0 (by omega))) (Ne.symm (hq0 hb)) hne)
      with h1 | h1
    · have := angRank_lt_angRank hx hP hn (hq0 hb) (hq0 (by omega)) (flip h1)
      rw [hqr a (by omega), hqr b hb] at this; omega
    · exact h1
  exact ⟨i₀, q, inH, hq0, hord⟩

/-- **A fan of `n - 2` triangles.** For `n ≥ 3` points with no three on a line
there are `n - 2` triangles on three distinct points each, with pairwise
disjoint interiors. -/
theorem exists_fan {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ∃ t : Fin (n - 2) → Fin n × Fin n × Fin n,
      (∀ k, (t k).1 ≠ (t k).2.1 ∧ (t k).1 ≠ (t k).2.2 ∧ (t k).2.1 ≠ (t k).2.2) ∧
      (univ : Set (Fin (n - 2))).PairwiseDisjoint fun k => interior (triOf x (t k)).toSet := by
  obtain ⟨i₀, q, inH, hq0, hord⟩ := exists_angular_order x hn hx
  have hccw : ∀ k : Fin (n - 2), (triOf x (i₀, q k, q (k + 1))).IsCCW := fun k =>
    hord k (k + 1) (by omega) (by omega)
  refine ⟨fun k => (i₀, q k, q (k + 1)), fun k => ⟨Ne.symm (hq0 (by omega)),
    Ne.symm (hq0 (by omega)), fun h => ?_⟩, ?_⟩
  · have := hord k (k + 1) (by omega) (by omega)
    simp only at h
    rw [h] at this; simp at this
  intro k _ m _ hkm
  rw [Function.onFun, Set.disjoint_left]
  -- the interior of the triangle at `k`, in orientations
  have mem : ∀ (k : Fin (n - 2)) {p}, p ∈ interior (triOf x (i₀, q k, q (k + 1))).toSet →
      0 < orient (x i₀) (x (q k)) p ∧ 0 < orient (x i₀) p (x (q (k + 1)))  := by
    intro k p hp
    obtain ⟨h1, -, h3⟩ := (Triangle.mem_interior_toSet_iff (hccw k) p).mp hp
    have h3' : 0 < orient (x (q (k + 1))) (x i₀) p := h3
    exact ⟨h1, by rw [orient_rotate]; exact h3'⟩
  -- the earlier triangle's interior is before its last ray, the later one's after its first
  have key : ∀ k m : Fin (n - 2), k.val < m.val → ∀ p,
      p ∈ interior (triOf x (i₀, q k, q (k + 1))).toSet →
      p ∉ interior (triOf x (i₀, q m, q (m + 1))).toSet := by
    intro k m hlt p hk hm
    obtain ⟨-, hk2⟩ := mem k hk
    obtain ⟨hm1, hm2⟩ := mem m hm
    have hpH : LexAfter (x i₀) p := lexAfter_of_between (inH (hq0 (by omega))) (inH (hq0 (by omega)))
      (hord m (m + 1) (by omega) (by omega)) hm1 hm2
    rcases Nat.lt_or_ge (k.val + 1) m.val with h | h
    · have := orient_trans hpH (inH (hq0 (by omega))) (inH (hq0 (by omega))) hk2
        (hord (k + 1) m h (by omega))
      rw [orient_swap₂₃] at this; linarith
    · have hm' : m.val = k.val + 1 := by omega
      rw [hm'] at hm1
      rw [orient_swap₂₃] at hk2; linarith
  intro p hp1 hp2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkm) with h | h
  · exact key k m h p hp1 hp2
  · exact key m k h p hp2 hp1

/-- **A small triangle among `n` points of a convex set.** For `n ≥ 3` points of
a convex set `K` of finite measure, some three distinct ones span a triangle
of area at most `volume K / (n - 2)`. With three on a line, that triangle has
area 0. -/
theorem exists_small_triangle {K : Set Point2D} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤)
    {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Point2D) (hxK : ∀ i, x i ∈ K) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ (volume K).toReal / (n - 2 : ℕ) := by
  by_cases hx : NoThreeCollinear x
  · obtain ⟨t, hdist, hdisj⟩ := exists_fan x hn hx
    have hne : (Finset.univ : Finset (Fin (n - 2))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, -, hk⟩ := exists_area_le Finset.univ hne (fun k => triOf x (t k)) hfin
      (fun k _ => convexHull_min (by
        intro p hp
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> exact hxK _) hK)
      (by simpa using hdisj)
    refine ⟨(t k).1, (t k).2.1, (t k).2.2, (hdist k).1, (hdist k).2.1, (hdist k).2.2, ?_⟩
    simpa [triOf, Triangle.signedArea2] using hk
  · simp only [NoThreeCollinear, not_forall] at hx
    obtain ⟨i, j, k, hij, hik, hjk, h⟩ := hx
    refine ⟨i, j, k, hij, hik, hjk, ?_⟩
    rw [not_not] at h
    rw [h, abs_zero, zero_div]
    positivity

/-- **A fan plus a pocket, or a convex chain.** For `n ≥ 3` points with no three
on a line, either there are `n - 1` triangles on three distinct points each
with pairwise disjoint interiors, or the points, enumerated in angular order
around the lexicographically first one, turn left at every consecutive triple
(they are the vertices of a convex polygon in that order). In the first case
the extra triangle is the pocket `Q_{a} Q_{a+2} Q_{a+1}` at a reflex vertex of
the fan polygon. -/
theorem exists_fan_pocket_or_convex {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) :
    (∃ t : Fin (n - 1) → Fin n × Fin n × Fin n,
      (∀ k, (t k).1 ≠ (t k).2.1 ∧ (t k).1 ≠ (t k).2.2 ∧ (t k).2.1 ≠ (t k).2.2) ∧
      (univ : Set (Fin (n - 1))).PairwiseDisjoint fun k => interior (triOf x (t k)).toSet) ∨
    (∃ (i₀ : Fin n) (q : ℕ → Fin n), (∀ {a}, a < n - 1 → q a ≠ i₀) ∧
      (∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b))) ∧
      (∀ a, a + 2 < n - 1 → 0 < orient (x (q a)) (x (q (a + 1))) (x (q (a + 2))))) := by
  obtain ⟨i₀, q, inH, hq0, hord⟩ := exists_angular_order x hn hx
  by_cases hconv : ∀ a, a + 2 < n - 1 → 0 < orient (x (q a)) (x (q (a + 1))) (x (q (a + 2)))
  · exact Or.inr ⟨i₀, q, hq0, hord, hconv⟩
  left
  push Not at hconv
  obtain ⟨a, ha, hle⟩ := hconv
  set P := x i₀
  set A := x (q a); set B := x (q (a + 1)); set C := x (q (a + 2))
  have hneq : ∀ {u v}, u < v → v < n - 1 → q u ≠ q v := fun huv hv h => by
    have := hord _ _ huv hv; rw [h] at this; simp at this
  have hABC : orient A B C < 0 := lt_of_le_of_ne hle
    (hx _ _ _ (hneq (by omega) (by omega)) (hneq (by omega) (by omega)) (hneq (by omega) ha))
  have hD : 0 < orient A C B := by rw [orient_swap₂₃]; linarith
  -- the fan triangles' interiors
  have fanMem : ∀ m, m + 1 < n - 1 → ∀ {p}, p ∈ interior (triOf x (i₀, q m, q (m + 1))).toSet →
      0 < orient P (x (q m)) p ∧ 0 < orient (x (q m)) (x (q (m + 1))) p ∧
        0 < orient P p (x (q (m + 1))) := by
    intro m hm p hp
    obtain ⟨h1, h2, h3⟩ := (Triangle.mem_interior_toSet_iff
      (show (triOf x (i₀, q m, q (m + 1))).IsCCW from hord m (m + 1) (by omega) hm) p).mp hp
    have h3' : 0 < orient (x (q (m + 1))) P p := h3
    exact ⟨h1, h2, by rw [orient_rotate]; exact h3'⟩
  have fanH : ∀ m, m + 1 < n - 1 → ∀ {p}, p ∈ interior (triOf x (i₀, q m, q (m + 1))).toSet →
      LexAfter P p := fun m hm p hp =>
    lexAfter_of_between (inH (hq0 (by omega))) (inH (hq0 hm)) (hord m (m + 1) (by omega) hm)
      (fanMem m hm hp).1 (fanMem m hm hp).2.2
  -- the pocket's interior lies strictly inside the angle from `A` to `C`
  have pocketMem : ∀ {p}, p ∈ interior (triOf x (q a, q (a + 2), q (a + 1))).toSet →
      0 < orient A C p ∧ 0 < orient C B p ∧ 0 < orient B A p ∧ 0 < orient P A p ∧
        0 < orient P p C := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (Triangle.mem_interior_toSet_iff
      (show (triOf x (q a, q (a + 2), q (a + 1))).IsCCW from hD) p).mp hp
    have hPAB := hord a (a + 1) (by omega) (by omega)
    have hPAC := hord a (a + 2) (by omega) ha
    have hPBC := hord (a + 1) (a + 2) (by omega) ha
    have i1 : orient A C B * orient P A p =
        orient A C p * orient P A B + orient B A p * orient P A C := by
      simp only [orient_def]; ring
    have i2 : orient A C B * orient P p C =
        orient C B p * orient P A C + orient A C p * orient P B C := by
      simp only [orient_def]; ring
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · have : 0 < orient A C B * orient P A p := by rw [i1]; exact add_pos (mul_pos h1 hPAB) (mul_pos h3 hPAC)
      exact pos_of_mul_pos_right this hD.le
    · have : 0 < orient A C B * orient P p C := by rw [i2]; exact add_pos (mul_pos h2 hPAC) (mul_pos h1 hPBC)
      exact pos_of_mul_pos_right this hD.le
  -- two fan triangles
  have fanFan : ∀ m m', m < m' → m' + 1 < n - 1 → ∀ p,
      p ∈ interior (triOf x (i₀, q m, q (m + 1))).toSet →
      p ∉ interior (triOf x (i₀, q m', q (m' + 1))).toSet := by
    intro m m' hlt hm' p hk hm
    have hk2 := (fanMem m (by omega) hk).2.2
    have hm1 := (fanMem m' hm' hm).1
    rcases Nat.lt_or_ge (m + 1) m' with h | h
    · have := orient_trans (fanH m' hm' hm) (inH (hq0 (by omega))) (inH (hq0 (by omega))) hk2
        (hord (m + 1) m' h (by omega))
      rw [orient_swap₂₃] at this; linarith
    · have hm'' : m' = m + 1 := by omega
      rw [hm''] at hm1
      rw [orient_swap₂₃] at hk2; linarith
  -- a fan triangle and the pocket
  have fanPocket : ∀ m, m + 1 < n - 1 → ∀ p,
      p ∈ interior (triOf x (i₀, q m, q (m + 1))).toSet →
      p ∉ interior (triOf x (q a, q (a + 2), q (a + 1))).toSet := by
    intro m hm p hf hpk
    obtain ⟨k1, k2, k3, k4, k5⟩ := pocketMem hpk
    obtain ⟨f1, f2, f3⟩ := fanMem m hm hf
    have hpH := fanH m hm hf
    rcases Nat.lt_or_ge (m + 1) a with h | h
    · have := orient_trans hpH (inH (hq0 (by omega))) (inH (hq0 (by omega))) f3
        (hord (m + 1) a h (by omega))
      rw [orient_swap₂₃] at this; linarith
    rcases Nat.lt_or_ge m a with h' | h'
    · have : m + 1 = a := by omega
      rw [this] at f3; rw [orient_swap₂₃] at f3; linarith
    rcases Nat.lt_or_ge m (a + 1) with h'' | h''
    · have : m = a := by omega
      subst this
      have : orient B A p = -orient A B p := by rw [orient_swap₁₂]
      linarith
    rcases Nat.lt_or_ge m (a + 2) with h3 | h3
    · have : m = a + 1 := by omega
      subst this
      have : orient C B p = -orient B C p := by rw [orient_swap₁₂]
      linarith
    rcases Nat.lt_or_ge (a + 2) m with h4 | h4
    · have := orient_trans hpH (inH (hq0 ha)) (inH (hq0 (by omega))) k5
        (hord (a + 2) m h4 (by omega))
      rw [orient_swap₂₃] at this; linarith
    · have : m = a + 2 := by omega
      subst this
      rw [orient_swap₂₃] at k5; linarith
  let t : Fin (n - 1) → Fin n × Fin n × Fin n := fun m =>
    if m.val < n - 2 then (i₀, q m, q (m + 1)) else (q a, q (a + 2), q (a + 1))
  refine ⟨t, fun m => ?_, ?_⟩
  · simp only [t]
    split_ifs with h
    · refine ⟨Ne.symm (hq0 (by omega)), Ne.symm (hq0 (by omega)), hneq (by omega) (by omega)⟩
    · exact ⟨hneq (by omega) ha, hneq (by omega) (by omega),
        fun e => hneq (show a + 1 < a + 2 by omega) ha e.symm⟩
  intro m _ m' _ hmm
  rw [Function.onFun, Set.disjoint_left]
  intro p hp hp'
  simp only [t] at hp hp'
  have hne := Fin.val_ne_of_ne hmm
  split_ifs at hp hp' with h1 h2 h2
  · rcases lt_or_gt_of_ne hne with h | h
    · exact fanFan m m' h (by omega) p hp hp'
    · exact fanFan m' m h (by omega) p hp' hp
  · exact fanPocket m (by omega) p hp hp'
  · exact fanPocket m' (by omega) p hp' hp
  · omega

/-- Points enumerated in angular order around `x i₀` that turn left at every
consecutive triple: the vertices of a convex polygon, in order. -/
def ConvexChain {n : ℕ} (x : Fin n → Point2D) : Prop :=
  ∃ (i₀ : Fin n) (q : ℕ → Fin n), (∀ {a}, a < n - 1 → q a ≠ i₀) ∧
    (∀ a b, a < b → b < n - 1 → 0 < orient (x i₀) (x (q a)) (x (q b))) ∧
    (∀ a, a + 2 < n - 1 → 0 < orient (x (q a)) (x (q (a + 1))) (x (q (a + 2))))

/-- **A smaller triangle unless the points are in convex position.** For `n ≥ 3`
points of a convex set `K` of finite measure, no three on a line, either some
three span area at most `volume K / (n - 1)`, or the points form a convex
chain. -/
theorem exists_small_triangle_or_convex {K : Set Point2D} (hK : Convex ℝ K)
    (hfin : volume K ≠ ⊤) {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Point2D) (hxK : ∀ i, x i ∈ K)
    (hx : NoThreeCollinear x) :
    (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ (volume K).toReal / (n - 1 : ℕ)) ∨ ConvexChain x := by
  rcases exists_fan_pocket_or_convex x hn hx with ⟨t, hdist, hdisj⟩ | h
  · left
    have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, -, hk⟩ := exists_area_le Finset.univ hne (fun k => triOf x (t k)) hfin
      (fun k _ => convexHull_min (by
        intro p hp
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> exact hxK _) hK)
      (by simpa using hdisj)
    refine ⟨(t k).1, (t k).2.1, (t k).2.2, (hdist k).1, (hdist k).2.1, (hdist k).2.2, ?_⟩
    simpa [triOf, Triangle.signedArea2] using hk
  · exact Or.inr h

end ComputationalGeometry
