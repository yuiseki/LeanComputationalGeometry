import LeanComputationalGeometry.SegmentDistance

/-!
# Simplifying a line for all scales at once (Douglas–Peucker)

Between two kept points `i < j` of a line, the point farthest from the chord is kept if it is
farther than the tolerance, and the two halves are treated in the same way.  Programs that need a
line at many scales do this once: *which* point is the farthest does not depend on the tolerance,
so every point gets the level, the least of the distances on the way to it, up to which it is
kept.

The distance of the point `k` from the chord of `i` and `j` is any `D i j k`, so the results hold
for distances and squared distances, to the segment or to the line.

* `scan`: the loop for the farthest point, the first of those as far.
* `kept`: the points kept at a tolerance; `level`: the levels.
* `mem_kept_iff_lt_level`: **one pass gives the points of every tolerance**, down to the finest one
  the pass was made for.
* `kept_anti`: a coarser line has no point that a finer one lacks.
* `exists_chord_of_notMem_kept`: **every dropped point is within the tolerance of the chord that
  replaces it.**
* `kept_scale`: scaling the points and the tolerance alike changes nothing.
* `dist_segment_le`: the bound for points of the plane.

Nothing here says that a simplified ring does not cross itself; it can. See `SimplifySimple.lean`.
-/

namespace ComputationalGeometry.Simplify

/-- The loop: the first index with the largest value above the start, and that value. -/
noncomputable def scan (f : ℕ → ℝ) : List ℕ → ℕ × ℝ → ℕ × ℝ
  | [], r => r
  | m :: l, r => scan f l (if r.2 < f m then (m, f m) else r)

theorem scan_spec (f : ℕ → ℝ) (l : List ℕ) (r : ℕ × ℝ) :
    (scan f l r = r ∧ ∀ m ∈ l, f m ≤ r.2) ∨
      ((scan f l r).1 ∈ l ∧ (scan f l r).2 = f (scan f l r).1 ∧ r.2 < (scan f l r).2 ∧
        ∀ m ∈ l, f m ≤ (scan f l r).2) := by
  induction l generalizing r with
  | nil => left; simp [scan]
  | cons a l ih =>
    rw [scan]
    split_ifs with h
    · right
      rcases ih (a, f a) with ⟨e, h2⟩ | ⟨h1, h2, h3, h4⟩
      · rw [e]
        exact ⟨List.mem_cons_self, rfl, h, fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact le_rfl
          · exact h2 m hm⟩
      · exact ⟨List.mem_cons_of_mem _ h1, h2, h.trans h3, fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact h3.le
          · exact h4 m hm⟩
    · rcases ih r with ⟨e, h2⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl ⟨e, fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact not_lt.1 h
          · exact h2 m hm⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2, h3, fun m hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact (not_lt.1 h).trans h3.le
          · exact h4 m hm⟩

/-- **The farthest point does not depend on where the loop starts**, as long as something is
farther than both starts. -/
theorem scan_congr (f : ℕ → ℝ) (l : List ℕ) {r r' : ℕ × ℝ} (hr : r.2 ≤ r'.2)
    (h : ∃ m ∈ l, r'.2 < f m) : scan f l r = scan f l r' := by
  induction l generalizing r r' with
  | nil => simp at h
  | cons a l ih =>
    rw [scan, scan]
    by_cases h' : r'.2 < f a
    · rw [ite_eq_left h', ite_eq_left (hr.trans_lt h')]
    · rw [ite_eq_right h']
      have h2 : ∃ m ∈ l, r'.2 < f m := by
        obtain ⟨m, hm, hf⟩ := h
        rcases List.mem_cons.1 hm with rfl | hm
        · exact absurd hf h'
        · exact ⟨m, hm, hf⟩
      split_ifs with h3
      · exact ih (not_lt.1 h') h2
      · exact ih hr h2

/-- The indices strictly between `i` and `j`. -/
def between (i j : ℕ) : List ℕ := List.range' (i + 1) (j - i - 1)

theorem mem_between {i j m : ℕ} : m ∈ between i j ↔ i < m ∧ m < j := by
  rw [between, List.mem_range'_1]
  omega

variable (D : ℕ → ℕ → ℕ → ℝ)

/-- The farthest point between `i` and `j` and its distance, if farther than `t`; else `0`. -/
noncomputable def farthest (t : ℝ) (i j : ℕ) : ℕ × ℝ := scan (D i j) (between i j) (0, t)

/-- What `farthest` returns. -/
theorem farthest_spec (t : ℝ) (i j : ℕ) :
    ((farthest D t i j).1 = 0 ∧ ∀ m, i < m → m < j → D i j m ≤ t) ∨
      ((i < (farthest D t i j).1 ∧ (farthest D t i j).1 < j) ∧
        (farthest D t i j).2 = D i j (farthest D t i j).1 ∧ t < (farthest D t i j).2 ∧
        ∀ m, i < m → m < j → D i j m ≤ (farthest D t i j).2) := by
  rcases scan_spec (D i j) (between i j) (0, t) with ⟨e, h⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨by rw [farthest, e], fun m h1 h2 => h m (mem_between.2 ⟨h1, h2⟩)⟩
  · exact Or.inr ⟨mem_between.1 h1, h2, h3, fun m h1 h2 => h4 m (mem_between.2 ⟨h1, h2⟩)⟩

theorem farthest_congr {t t' : ℝ} (h : t ≤ t') {i j : ℕ}
    (hm : ∃ m, i < m ∧ m < j ∧ t' < D i j m) : farthest D t i j = farthest D t' i j := by
  obtain ⟨m, h1, h2, h3⟩ := hm
  exact scan_congr _ _ h ⟨m, mem_between.2 ⟨h1, h2⟩, h3⟩

/-- The points kept strictly between `i` and `j` at the tolerance `t`. -/
noncomputable def kept (t : ℝ) (i j : ℕ) : Finset ℕ :=
  if _h : i < (farthest D t i j).1 ∧ (farthest D t i j).1 < j then
    insert (farthest D t i j).1
      (kept t i (farthest D t i j).1 ∪ kept t (farthest D t i j).1 j)
  else ∅
termination_by j - i

/-- The level of the point `m` strictly between `i` and `j`, in one pass that stops at `fine`;
`-1` for the points it does not reach.  `above` is the least distance on the way here. -/
noncomputable def level (fine : ℝ) (i j : ℕ) (above : WithTop ℝ) (m : ℕ) : WithTop ℝ :=
  if h : i < (farthest D fine i j).1 ∧ (farthest D fine i j).1 < j then
    let k := (farthest D fine i j).1
    let d := min ((farthest D fine i j).2 : WithTop ℝ) above
    if m = k then d else if m < k then level fine i k d m else level fine k j d m
  else ((-1 : ℝ) : WithTop ℝ)
termination_by j - i

theorem lt_of_mem_kept {t : ℝ} {i j m : ℕ} (hm : m ∈ kept D t i j) : i < m ∧ m < j := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    rw [kept] at hm
    split_ifs at hm with h
    · rcases Finset.mem_insert.1 hm with rfl | hm
      · exact h
      · rcases Finset.mem_union.1 hm with hm | hm
        · have := ih _ (by omega) hm rfl
          omega
        · have := ih _ (by omega) hm rfl
          omega
    · simp at hm

/-- No level is above the least distance on the way. -/
theorem level_le (fine : ℝ) (i j : ℕ) (above : WithTop ℝ) (m : ℕ) :
    level D fine i j above m ≤ max above ((-1 : ℝ) : WithTop ℝ) := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j above with
  | _ n ih =>
    rw [level]
    split_ifs with h
    · dsimp only
      have hd : max (min ((farthest D fine i j).2 : WithTop ℝ) above) ((-1 : ℝ) : WithTop ℝ) ≤
          max above ((-1 : ℝ) : WithTop ℝ) := max_le_max_right _ (min_le_right _ _)
      split_ifs
      · exact (le_max_left _ _).trans hd
      · exact (ih _ (by omega) _ _ _ rfl).trans hd
      · exact (ih _ (by omega) _ _ _ rfl).trans hd
    · exact le_max_right _ _

/-- **One pass for all tolerances**: at a tolerance `t`, not finer than the pass, a point is kept
exactly when its level is above `t`. -/
theorem mem_kept_iff_lt_level {fine t : ℝ} (hf : fine ≤ t) (h0 : 0 ≤ t) {i j m : ℕ}
    (hi : i < m) (hj : m < j) {above : WithTop ℝ} (ha : (t : WithTop ℝ) < above) :
    m ∈ kept D t i j ↔ (t : WithTop ℝ) < level D fine i j above m := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j above with
  | _ n ih =>
    have hneg : ((-1 : ℝ) : WithTop ℝ) ≤ (t : WithTop ℝ) := WithTop.coe_le_coe.2 (by linarith)
    by_cases hex : ∃ m, i < m ∧ m < j ∧ t < D i j m
    · have e := farthest_congr D hf hex
      rcases farthest_spec D t i j with ⟨_, h⟩ | ⟨h1, h2, h3, h4⟩
      · obtain ⟨m', a, b, c⟩ := hex
        exact absurd (h m' a b) (not_le.2 c)
      have hd : (t : WithTop ℝ) < min ((farthest D t i j).2 : WithTop ℝ) above :=
        lt_min (WithTop.coe_lt_coe.2 h3) ha
      rw [kept, level, e, dite_eq_left h1, dite_eq_left h1]
      dsimp only
      split_ifs with hk hk'
      · simp [hk, hd]
      · rw [← ih _ (by omega) hi hk' hd rfl]
        simp only [Finset.mem_insert, Finset.mem_union]
        exact ⟨fun h => h.resolve_left hk |>.resolve_right fun h' => by
          have := (lt_of_mem_kept D h').1; omega, fun h => Or.inr (Or.inl h)⟩
      · rw [← ih _ (by omega) (by omega) hj hd rfl]
        simp only [Finset.mem_insert, Finset.mem_union]
        exact ⟨fun h => h.resolve_left hk |>.resolve_left fun h' => by
          have := (lt_of_mem_kept D h').2; omega, fun h => Or.inr (Or.inr h)⟩
    · push Not at hex
      have h1 : m ∉ kept D t i j := by
        rw [kept]
        rcases farthest_spec D t i j with ⟨_, _⟩ | ⟨h1, h2, h3, _⟩
        · rw [dite_eq_right (by omega)]; simp
        · exact absurd (hex _ h1.1 h1.2) (by rw [← h2]; exact not_le.2 h3)
      refine iff_of_false h1 (not_lt.2 ?_)
      rw [level]
      split_ifs with h
      · dsimp only
        have hle : min ((farthest D fine i j).2 : WithTop ℝ) above ≤ t := by
          refine (min_le_left _ _).trans (WithTop.coe_le_coe.2 ?_)
          rcases farthest_spec D fine i j with ⟨h', _⟩ | ⟨h1, h2, _⟩
          · omega
          · rw [h2]; exact hex _ h1.1 h1.2
        split_ifs
        · exact hle
        · exact (level_le D _ _ _ _ _).trans (max_le hle hneg)
        · exact (level_le D _ _ _ _ _).trans (max_le hle hneg)
      · exact hneg

/-- **Coarser lines are made of points of finer ones.** -/
theorem kept_anti {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t') (i j : ℕ) :
    kept D t' i j ⊆ kept D t i j := by
  intro m hm
  obtain ⟨hi, hj⟩ := lt_of_mem_kept D hm
  rw [mem_kept_iff_lt_level D h (h0.trans h) hi hj (WithTop.coe_lt_top _)] at hm
  rw [mem_kept_iff_lt_level D le_rfl h0 hi hj (WithTop.coe_lt_top _)]
  exact (WithTop.coe_le_coe.2 h).trans_lt hm

/-- **The error of a simplified line.**  A dropped point lies between two neighbouring points of the
simplified line and is within the tolerance of their chord. -/
theorem exists_chord_of_notMem_kept {t : ℝ} {i j m : ℕ} (hi : i < m) (hj : m < j)
    (hm : m ∉ kept D t i j) :
    ∃ p q, (p = i ∨ p ∈ kept D t i j) ∧ (q = j ∨ q ∈ kept D t i j) ∧ p < m ∧ m < q ∧
      (∀ x ∈ kept D t i j, ¬(p < x ∧ x < q)) ∧ D p q m ≤ t := by
  induction hn : j - i using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    rcases farthest_spec D t i j with ⟨h, h2⟩ | ⟨h1, -⟩
    · have e : kept D t i j = ∅ := by rw [kept, dite_eq_right (by omega)]
      exact ⟨i, j, Or.inl rfl, Or.inl rfl, hi, hj, by simp [e], h2 m hi hj⟩
    · have e : kept D t i j = insert (farthest D t i j).1
          (kept D t i (farthest D t i j).1 ∪ kept D t (farthest D t i j).1 j) := by
        rw [kept, dite_eq_left h1]
      set k := (farthest D t i j).1
      rw [e] at hm ⊢
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hm ⊢
      rcases lt_or_gt_of_ne hm.1 with hk | hk
      · obtain ⟨p, q, hp, hq, a, b, c, d⟩ := ih _ (by omega) hi hk hm.2.1 rfl
        have hqk : q ≤ k := by
          rcases hq with rfl | hq
          · exact le_rfl
          · exact (lt_of_mem_kept D hq).2.le
        refine ⟨p, q, by tauto, by tauto, a, b, ?_, d⟩
        rintro x (rfl | hx | hx)
        · omega
        · exact c x hx
        · have := (lt_of_mem_kept D hx).1
          omega
      · obtain ⟨p, q, hp, hq, a, b, c, d⟩ := ih _ (by omega) hk hj hm.2.2 rfl
        have hpk : k ≤ p := by
          rcases hp with rfl | hp
          · exact le_rfl
          · exact (lt_of_mem_kept D hp).1.le
        refine ⟨p, q, by tauto, by tauto, a, b, ?_, d⟩
        rintro x (rfl | hx | hx)
        · omega
        · have := (lt_of_mem_kept D hx).2
          omega
        · exact c x hx

theorem scan_scale {c : ℝ} (hc : 0 < c) (f : ℕ → ℝ) (l : List ℕ) (r : ℕ × ℝ) :
    scan (fun m => c * f m) l (r.1, c * r.2) = ((scan f l r).1, c * (scan f l r).2) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [scan, scan]
    by_cases h : r.2 < f a
    · rw [ite_eq_left h, ite_eq_left (by exact mul_lt_mul_of_pos_left h hc)]
      exact ih (a, f a)
    · rw [ite_eq_right h, ite_eq_right (by
        exact not_lt.2 (mul_le_mul_of_nonneg_left (not_lt.1 h) hc.le))]
      exact ih r

/-- **Scaling changes nothing**: distances and tolerance times the same number. -/
theorem kept_scale {c : ℝ} (hc : 0 < c) (t : ℝ) (i j : ℕ) :
    kept (fun i j k => c * D i j k) (c * t) i j = kept D t i j := by
  have e : ∀ i j, (farthest (fun i j k => c * D i j k) (c * t) i j).1 = (farthest D t i j).1 :=
    fun i j => by
      have h := scan_scale hc (D i j) (between i j) (0, t)
      have h2 := congrArg Prod.fst h
      exact h2
  induction hn : j - i using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    rw [kept]
    conv_rhs => rw [kept]
    simp only [e]
    split_ifs with h
    · rw [ih _ (by omega) _ _ rfl, ih _ (by omega) _ _ rfl]
    · rfl

/-! ## Points of the plane -/

/-- The squared distance of a point of a line from a chord. -/
noncomputable def chordSqDist (P : ℕ → Point2D) (i j k : ℕ) : ℝ := segSqDist (P i) (P j) (P k)

/-- **Every point of the line is within `ε` of the simplified line.** -/
theorem dist_segment_le (P : ℕ → Point2D) {ε : ℝ} (hε : 0 ≤ ε) {i j m : ℕ} (hi : i < m)
    (hj : m < j) (hm : m ∉ kept (chordSqDist P) (ε ^ 2) i j) :
    ∃ p q, (p = i ∨ p ∈ kept (chordSqDist P) (ε ^ 2) i j) ∧
      (q = j ∨ q ∈ kept (chordSqDist P) (ε ^ 2) i j) ∧ p < m ∧ m < q ∧
      (∀ x ∈ kept (chordSqDist P) (ε ^ 2) i j, ¬(p < x ∧ x < q)) ∧
      ∃ y ∈ segment ℝ (P p) (P q), dist (P m) y ≤ ε := by
  obtain ⟨p, q, hp, hq, a, b, c, d⟩ := exists_chord_of_notMem_kept _ hi hj hm
  refine ⟨p, q, hp, hq, a, b, c, _, closestOnSeg_mem _ _ (P m), ?_⟩
  rw [dist_eq_sqrt_sqDist]
  exact Real.sqrt_le_iff.2 ⟨hε, d⟩

end ComputationalGeometry.Simplify
