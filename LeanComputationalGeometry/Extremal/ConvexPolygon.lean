import LeanComputationalGeometry.Extremal.Ear
import LeanComputationalGeometry.Extremal.Fan

/-!
# Convex polygons: global convexity, monotone chains and the L1 perimeter

A sequence of points `V : Fin n → Point2D` is `StrictlyConvexSeq` when every
three of them, in index order, turn left: `0 < orient (V i) (V j) (V k)` for
`i < j < k`. These are the vertices of a strictly convex polygon in
counterclockwise order. (Local left turns at consecutive vertices alone do not
give this: a pentagram turns left at every vertex. Distinct vertices follow,
since equal points have orientation 0.)

- `four_convex`, `chain_convex`: points in angular order around a base point
  `O` (`0 < orient O (Q a) (Q b)` for `a < b`) that turn left at consecutive
  triples turn left at every triple in order. The key identity is
  `[bc] · orient a b d = [ab] · orient b c d + [bd] · orient a b c`, with
  `[uv] = orient O u v`.
- `no_valley`, `sum_abs_sub_of_no_valley`, `sum_abs_lf_eq`: along a strictly
  convex polygon every linear functional `α x + β y` goes up once and down
  once (started at its minimum, there is no strict valley), so its total
  variation is twice its range. Equal coordinates, vertical or horizontal
  edges and several extreme vertices are allowed.
- `l1_perimeter_eq`: the L1 perimeter is `2 (width + height)` of the bounding
  box; `l1_perimeter_le`: at most `2 (w + h)` in any `w × h` box.
- `ConvexChain.exists_seq`: a `ConvexChain` (`Extremal/Fan.lean`: angular
  order around a base point and local left turns) read from its base point
  is a strictly convex polygon. With `exists_small_ear`
  (`Extremal/Ear.lean`): `exists_small_triangle_of_convexChain`.
-/

namespace ComputationalGeometry

open Point2D

/-- **Four points in angular order.** Around a base point `O`, if `a, b, c, d`
come in this angular order and `a b c`, `b c d` turn left, so do `a b d` and
`a c d`. -/
theorem four_convex {O a b c d : Point2D} (hab : 0 < orient O a b) (hac : 0 < orient O a c)
    (hbc : 0 < orient O b c) (hbd : 0 < orient O b d) (hcd : 0 < orient O c d)
    (h₁ : 0 < orient a b c) (h₂ : 0 < orient b c d) :
    0 < orient a b d ∧ 0 < orient a c d := by
  have i1 : orient O b c * orient a b d = orient O a b * orient b c d + orient O b d * orient a b c := by
    simp only [orient_def]; ring
  have i2 : orient O b c * orient a c d = orient O c d * orient a b c + orient O a c * orient b c d := by
    simp only [orient_def]; ring
  refine ⟨pos_of_mul_pos_right (by rw [i1]; positivity) hbc.le,
    pos_of_mul_pos_right (by rw [i2]; positivity) hbc.le⟩

/-- **Local to global convexity.** Points in angular order around `O` that turn
left at every consecutive triple turn left at every triple in order. -/
theorem chain_convex {O : Point2D} {m : ℕ} (Q : ℕ → Point2D)
    (hang : ∀ a b, a < b → b < m → 0 < orient O (Q a) (Q b))
    (hloc : ∀ a, a + 2 < m → 0 < orient (Q a) (Q (a + 1)) (Q (a + 2))) :
    ∀ k l r, k < l → l < r → r < m → 0 < orient (Q k) (Q l) (Q r) := by
  suffices h : ∀ g, ∀ k l r, r - k ≤ g → k < l → l < r → r < m → 0 < orient (Q k) (Q l) (Q r) from
    fun k l r h1 h2 h3 => h _ k l r le_rfl h1 h2 h3
  intro g
  induction g with
  | zero => intro k l r hg h1 h2 _; omega
  | succ g ih =>
    intro k l r hg hkl hlr hr
    rcases Nat.lt_or_ge (r - k) 3 with h3 | h3
    · have hl : l = k + 1 := by omega
      have hr' : r = k + 2 := by omega
      subst hl hr'
      exact hloc k hr
    · rcases Nat.lt_or_ge l (r - 1) with hl | hl
      · -- a = k, b = l, c = r - 1, d = r: get orient k l r
        have := four_convex (O := O) (hang k l hkl (by omega)) (hang k (r - 1) (by omega) (by omega))
          (hang l (r - 1) hl (by omega)) (hang l r hlr hr) (hang (r - 1) r (by omega) hr)
          (ih k l (r - 1) (by omega) hkl hl (by omega)) (ih l (r - 1) r (by omega) hl (by omega) hr)
        exact this.1
      · -- l = r - 1: a = k, b = k + 1, c = r - 1, d = r: get orient k (r - 1) r
        have hl' : l = r - 1 := by omega
        subst hl'
        exact (four_convex (O := O) (hang k (k + 1) (by omega) (by omega))
          (hang k (r - 1) (by omega) (by omega)) (hang (k + 1) (r - 1) (by omega) (by omega))
          (hang (k + 1) r (by omega) hr) (hang (r - 1) r (by omega) hr)
          (ih k (k + 1) (r - 1) (by omega) (by omega) (by omega) (by omega))
          (ih (k + 1) (r - 1) r (by omega) (by omega) (by omega) hr)).2

/-- The linear functional `p ↦ α x + β y`. -/
def lf (α β : ℝ) (p : Point2D) : ℝ := α * p.x + β * p.y

/-- **No strict valley.** Around a base point `O` at which the functional `f`
is smallest, a point `b` between `a` and `c` in angular order, with `a b c`
turning left, has `f b ≥ min (f a) (f c)`. -/
theorem no_valley {O a b c : Point2D} (α β : ℝ) (hab : 0 < orient O a b) (hbc : 0 < orient O b c)
    (hac : 0 < orient O a c) (habc : 0 < orient a b c) (ha : lf α β O ≤ lf α β a)
    (hc : lf α β O ≤ lf α β c) : min (lf α β a) (lf α β c) ≤ lf α β b := by
  have hcomb : orient O a c * (lf α β b - lf α β O) =
      orient O b c * (lf α β a - lf α β O) + orient O a b * (lf α β c - lf α β O) := by
    simp only [lf, orient_def]; ring
  have hsum : orient a b c = orient O a b + orient O b c - orient O a c := by
    simp only [orient_def]; ring
  set m := min (lf α β a) (lf α β c) - lf α β O
  have hm : 0 ≤ m := by simp only [m]; exact sub_nonneg.mpr (le_min ha hc)
  have hma : m ≤ lf α β a - lf α β O := by simp only [m]; linarith [min_le_left (lf α β a) (lf α β c)]
  have hmc : m ≤ lf α β c - lf α β O := by simp only [m]; linarith [min_le_right (lf α β a) (lf α β c)]
  have : orient O a c * m ≤ orient O a c * (lf α β b - lf α β O) := by
    rw [hcomb]
    nlinarith [mul_le_mul_of_nonneg_left hma hbc.le, mul_le_mul_of_nonneg_left hmc hab.le]
  have := le_of_mul_le_mul_left this hac
  simp only [m] at this
  linarith

/-- **Total variation of a unimodal cycle.** A sequence `w 0, …, w n` with
`w n = w 0` the least value, and no strict valley among `w 1, …, w (n - 1)`,
goes up once and down once: its total variation is twice its range. -/
theorem sum_abs_sub_of_no_valley {n : ℕ} (w : ℕ → ℝ) (hn : 0 < n) (hwn : w n = w 0)
    (hmin : ∀ i, i < n → w 0 ≤ w i)
    (hv : ∀ a b c, 1 ≤ a → a < b → b < c → c < n → min (w a) (w c) ≤ w b) :
    ∃ M, M < n ∧ (∀ i, i < n → w i ≤ w M) ∧
      ∑ i ∈ Finset.range n, |w (i + 1) - w i| = 2 * (w M - w 0) := by
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (Finset.range n) w ⟨0, Finset.mem_range.mpr hn⟩
  rw [Finset.mem_range] at hM
  have hmax' : ∀ i, i < n → w i ≤ w M := fun i hi => hmax i (Finset.mem_range.mpr hi)
  refine ⟨M, hM, hmax', ?_⟩
  -- up to `M`, then down
  have up : ∀ i, i < M → w i ≤ w (i + 1) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hmin 1 (by omega)
    · rcases Nat.lt_or_ge (i + 1) M with h | h
      · have := hv i (i + 1) M hi0 (by omega) h hM
        rwa [min_eq_left (hmax' i (by omega))] at this
      · have : i + 1 = M := by omega
        rw [this]; exact hmax' i (by omega)
  have down : ∀ i, M ≤ i → i < n → w (i + 1) ≤ w i := by
    intro i hi hin
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact hmax' (M + 1) h
      · rcases Nat.eq_zero_or_pos M with hM0 | hM0
        · -- `w 0` is the largest value: the sequence is constant
          have := hmax' (i + 1) h
          rw [hM0] at this
          linarith [hmin i hin]
        · have := hv M i (i + 1) hM0 hlt (by omega) h
          rwa [min_eq_right (hmax' (i + 1) h)] at this
    · have : i + 1 = n := by omega
      rw [this, hwn]; exact hmin i hin
  rw [← Finset.sum_range_add_sum_Ico _ hM.le]
  have h1 : ∑ i ∈ Finset.range M, |w (i + 1) - w i| = ∑ i ∈ Finset.range M, (w (i + 1) - w i) :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (by linarith [up i (Finset.mem_range.mp hi)])
  have h2 : ∑ i ∈ Finset.Ico M n, |w (i + 1) - w i| = ∑ i ∈ Finset.Ico M n, (w i - w (i + 1)) :=
    Finset.sum_congr rfl fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      rw [abs_of_nonpos (by linarith [down i hi1 hi2])]; ring
  rw [h1, h2, Finset.sum_range_sub (fun i => w i), Finset.sum_Ico_eq_sum_range]
  have h3 : ∑ k ∈ Finset.range (n - M), (w (M + k) - w (M + k + 1)) = w M - w n := by
    have := Finset.sum_range_sub' (fun k => w (M + k)) (n - M)
    simpa [show M + (n - M) = n by omega, add_assoc] using this
  rw [h3, hwn]; ring

/-- The vertices of a strictly convex polygon in counterclockwise order: every
three, in index order, turn left. -/
def StrictlyConvexSeq {n : ℕ} (V : Fin n → Point2D) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → 0 < orient (V i) (V j) (V k)

/-- Every vertex of a strictly convex sequence lies strictly to the left of
each nonclosing consecutive edge. The two cases use the ordered-triple
orientation directly or after a cyclic rotation. -/
theorem StrictlyConvexSeq.left_of_consecutive_edge
    {n : ℕ} (V : Fin n → Point2D) (hV : StrictlyConvexSeq V)
    {i k : Fin n} (hi : i.val + 1 < n) (hki : k ≠ i)
    (hkn : k ≠ ⟨i.val + 1, hi⟩) :
    0 < orient (V i) (V ⟨i.val + 1, hi⟩) (V k) := by
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  have hkn' : k.val ≠ i.val + 1 := fun h => hkn (Fin.ext h)
  rcases lt_or_gt_of_ne hki' with hlt | hgt
  · have hordered : k < i := Fin.mk_lt_mk.mpr hlt
    have hseq := hV k i ⟨i.val + 1, hi⟩ hordered
      (Fin.mk_lt_mk.mpr (by omega))
    rw [orient_rotate (V k) (V i) (V ⟨i.val + 1, hi⟩)]
    exact hseq
  · have hnext : (⟨i.val + 1, hi⟩ : Fin n) < k := by
      apply Fin.mk_lt_mk.mpr
      omega
    exact hV i ⟨i.val + 1, hi⟩ k (Fin.mk_lt_mk.mpr (by omega)) hnext

/-- The closing edge of a strictly convex sequence also has every other
vertex strictly to its left. -/
theorem StrictlyConvexSeq.left_of_closing_edge
    {n : ℕ} (V : Fin n → Point2D) (hV : StrictlyConvexSeq V)
    (hn : 3 ≤ n) {k : Fin n}
    (hkle : k.val < n - 1) (hkne : k.val ≠ 0) :
    0 < orient (V ⟨n - 1, by omega⟩) (V ⟨0, by omega⟩) (V k) := by
  have hsorted : (⟨0, by omega⟩ : Fin n) < k ∧ k < ⟨n - 1, by omega⟩ := by
    constructor
    · exact Fin.mk_lt_mk.mpr (by simpa using Nat.pos_of_ne_zero hkne)
    · exact Fin.mk_lt_mk.mpr hkle
  have h := hV ⟨0, by omega⟩ k ⟨n - 1, by omega⟩ hsorted.1 hsorted.2
  rw [orient_rotate] at h
  exact h

/-- The sequence started at index `s`, read cyclically, as a function on `ℕ`. -/
def rotSeq {n : ℕ} (V : Fin n → Point2D) (s : Fin n) (i : ℕ) : Point2D :=
  V ⟨(i + s) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by subst h; exact s.elim0))⟩

/-- Starting a strictly convex polygon at another vertex keeps it strictly convex. -/
theorem rotSeq_convex {n : ℕ} {V : Fin n → Point2D} (hV : StrictlyConvexSeq V) (s : Fin n)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < n) :
    0 < orient (rotSeq V s a) (rotSeq V s b) (rotSeq V s c) := by
  have hs := s.isLt
  have key : ∀ (A B C : Fin n), A < B → B < C → 0 < orient (V A) (V B) (V C) := hV
  unfold rotSeq
  by_cases h3 : c + s < n
  · simp only [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (show b + s < n by omega),
      Nat.mod_eq_of_lt (show a + s < n by omega)]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
  by_cases h2 : b + s < n
  · have ec : (c + s) % n = c + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ec, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show a + s < n by omega)]
    rw [orient_rotate]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
  by_cases h1 : a + s < n
  · have ec : (c + s) % n = c + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have eb : (b + s) % n = b + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ec, eb, Nat.mod_eq_of_lt h1]
    rw [← orient_rotate]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
  · have ec : (c + s) % n = c + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have eb : (b + s) % n = b + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have ea : (a + s) % n = a + s - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ec, eb, ea]
    exact key _ _ _ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)

/-- **Monotone chains.** Along a strictly convex polygon (`n ≥ 3`), every linear
functional `f = α x + β y` goes up once and down once: its total variation
around the polygon is twice its range, `2 (max f − min f)`. Ties (vertical or
horizontal edges, several extreme vertices) are allowed. -/
theorem sum_abs_lf_eq {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) (α β : ℝ) :
    ∃ s M : Fin n, (∀ i, lf α β (V s) ≤ lf α β (V i) ∧ lf α β (V i) ≤ lf α β (V M)) ∧
      ∑ i, |lf α β (V (i + 1)) - lf α β (V i)| = 2 * (lf α β (V M) - lf α β (V s)) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_min_image Finset.univ (fun i => lf α β (V i)) Finset.univ_nonempty
  set W := rotSeq V s
  set w : ℕ → ℝ := fun i => lf α β (W i)
  have hpos : 0 < n := by omega
  have hsl := s.isLt
  have hW0 : W 0 = V s := by simp [W, rotSeq, Nat.mod_eq_of_lt hsl]
  have hWn : W n = V s := by
    simp only [W, rotSeq]; congr 1; ext; simp [Nat.add_mod_left, Nat.mod_eq_of_lt hsl]
  -- every vertex is some `W j`
  have hsurj : ∀ i : Fin n, ∃ j, j < n ∧ W j = V i := by
    intro i
    refine ⟨(i + n - s) % n, Nat.mod_lt _ hpos, ?_⟩
    simp only [W, rotSeq]; congr 1; ext
    simp only
    rw [Nat.mod_add_mod, show i + n - s + s = i + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  have hmin : ∀ i, i < n → w 0 ≤ w i := fun i hi => by
    simp only [w, hW0]; exact hs _ (Finset.mem_univ _)
  have hv : ∀ a b c, 1 ≤ a → a < b → b < c → c < n → min (w a) (w c) ≤ w b := by
    intro a b c ha hab hbc hc
    exact no_valley α β (O := W 0) (rotSeq_convex hV s (show 0 < a by omega) hab (by omega))
      (rotSeq_convex hV s (show 0 < b by omega) hbc hc)
      (rotSeq_convex hV s (show 0 < a by omega) (hab.trans hbc) hc)
      (rotSeq_convex hV s hab hbc hc) (hmin a (by omega)) (hmin c hc)
  obtain ⟨M, hM, hmax, hsum⟩ := sum_abs_sub_of_no_valley w hpos (by simp [w, hW0, hWn]) hmin hv
  refine ⟨s, ⟨(M + s) % n, Nat.mod_lt _ hpos⟩, fun i => ⟨hs i (Finset.mem_univ _), ?_⟩, ?_⟩
  · obtain ⟨j, hj, hji⟩ := hsurj i
    have := hmax j hj
    simp only [w, ← hji] at this ⊢
    exact this
  · have hre : ∑ i ∈ Finset.range n, |w (i + 1) - w i| =
        ∑ i : Fin n, |lf α β (V (i + s + 1)) - lf α β (V (i + s))| := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => |w (i + 1) - w i|)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : (⟨((i : ℕ) + 1 + s) % n, Nat.mod_lt _ hpos⟩ : Fin n) = i + s + 1 := by
        ext
        rw [Fin.val_add, Fin.val_add, Fin.val_one', ← Nat.add_mod,
          show (i : ℕ) + 1 + s = i + s + 1 by ring]
      have e0 : (⟨((i : ℕ) + s) % n, Nat.mod_lt _ hpos⟩ : Fin n) = i + s := by
        ext; rw [Fin.val_add]
      simp only [w, W, rotSeq, e0, e1]
    have hshift : ∑ i : Fin n, |lf α β (V (i + s + 1)) - lf α β (V (i + s))| =
        ∑ i : Fin n, |lf α β (V (i + 1)) - lf α β (V i)| :=
      Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
    rw [← hshift, ← hre, hsum]
    simp [w, W, rotSeq, Nat.mod_eq_of_lt hsl]

/-- **The L1 perimeter of a convex polygon** is twice the sum of the width and
height of its bounding box. -/
theorem l1_perimeter_eq {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) :
    ∃ sx Mx sy My : Fin n, (∀ i, (V sx).x ≤ (V i).x ∧ (V i).x ≤ (V Mx).x) ∧
      (∀ i, (V sy).y ≤ (V i).y ∧ (V i).y ≤ (V My).y) ∧
      ∑ i, l1 (V (i + 1) - V i) = 2 * (((V Mx).x - (V sx).x) + ((V My).y - (V sy).y)) := by
  obtain ⟨sx, Mx, hx, hsx⟩ := sum_abs_lf_eq hn hV 1 0
  obtain ⟨sy, My, hy, hsy⟩ := sum_abs_lf_eq hn hV 0 1
  simp only [lf, one_mul, zero_mul, add_zero, zero_add] at hx hsx hy hsy
  refine ⟨sx, Mx, sy, My, hx, hy, ?_⟩
  simp only [l1, x_sub, y_sub, Finset.sum_add_distrib, hsx, hsy]
  ring

/-- A convex polygon in a `w × h` box has L1 perimeter at most `2 (w + h)`. -/
theorem l1_perimeter_le {n : ℕ} [NeZero n] {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) {x₀ y₀ w h : ℝ}
    (hbox : ∀ i, x₀ ≤ (V i).x ∧ (V i).x ≤ x₀ + w ∧ y₀ ≤ (V i).y ∧ (V i).y ≤ y₀ + h) :
    ∑ i, l1 (V (i + 1) - V i) ≤ 2 * (w + h) := by
  obtain ⟨sx, Mx, sy, My, -, -, heq⟩ := l1_perimeter_eq hn hV
  rw [heq]
  have := hbox sx; have := hbox Mx; have := hbox sy; have := hbox My
  linarith

/-- Points of a strictly convex polygon with `n ≥ 3` vertices are distinct. -/
theorem StrictlyConvexSeq.injective {n : ℕ} {V : Fin n → Point2D} (hn : 3 ≤ n)
    (hV : StrictlyConvexSeq V) : Function.Injective V := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun l _ => by
      by_cases hl : l = i
      · simp [hl]
      · simp [hcon l hl]
    have := Finset.card_le_card this
    simp at this
    have := Finset.card_le_two (a := i) (b := j)
    omega
  -- some ordering of `i, j, k` turns left, but two of its points coincide
  have hz : ∀ a b c : Fin n, a < b → b < c → 0 < orient (V a) (V b) (V c) := hV
  rcases lt_or_gt_of_ne hne with h | h
  · rcases lt_or_gt_of_ne hki with h2 | h2
    · have := hz k i j h2 h; simp [hij] at this
    · rcases lt_or_gt_of_ne hkj with h3 | h3
      · have := hz i k j h2 h3; simp [hij] at this
      · have := hz i j k h h3; simp [hij] at this
  · rcases lt_or_gt_of_ne hkj with h2 | h2
    · have := hz k j i h2 h; simp [hij] at this
    · rcases lt_or_gt_of_ne hki with h3 | h3
      · have := hz j k i h2 h3; simp [hij] at this
      · have := hz j i k h h3; simp [hij] at this

/-- A convex chain (`Extremal/Fan.lean`), read from its base point, is a
strictly convex polygon: local left turns plus the angular order give left
turns at every triple (`chain_convex`). -/
theorem ConvexChain.exists_seq {n : ℕ} (hn : 3 ≤ n) {x : Fin n → Point2D} (h : ConvexChain x) :
    ∃ σ : Fin n → Fin n, Function.Injective σ ∧ StrictlyConvexSeq (x ∘ σ) := by
  obtain ⟨i₀, q, -, hord, hloc⟩ := h
  let σ : Fin n → Fin n := fun k => if k.val = 0 then i₀ else q (k.val - 1)
  have hconv : StrictlyConvexSeq (x ∘ σ) := by
    intro i j k hij hjk
    have hj : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
    have hk : k.val ≠ 0 := by have := Fin.lt_def.mp hij; have := Fin.lt_def.mp hjk; omega
    have hij' := Fin.lt_def.mp hij
    have hjk' := Fin.lt_def.mp hjk
    have hkn := k.isLt
    simp only [Function.comp, σ, hj, hk, ↓reduceIte]
    split_ifs with hi
    · exact hord _ _ (by omega) (by omega)
    · exact chain_convex (O := x i₀) (m := n - 1) (fun a => x (q a)) hord hloc _ _ _
        (by omega) (by omega) (by omega)
  exact ⟨σ, (hconv.injective hn).of_comp, hconv⟩

/-- In `Fin n` with `n ≥ 3`, three consecutive indices are distinct. -/
theorem fin_three_consecutive {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i ≠ i + 1 ∧ i + 1 ≠ i + 1 + 1 ∧ i ≠ i + 1 + 1 := by
  have h1 : ∀ j : Fin n, j ≠ j + 1 := by
    intro j h
    have := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at this
    rcases Nat.lt_or_ge (j.val + 1) n with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at this; omega
    · rw [show j.val + 1 = n by omega, Nat.mod_self] at this; omega
  refine ⟨h1 i, h1 (i + 1), fun h => ?_⟩
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at this
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) n with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at this
    rcases Nat.lt_or_ge (i.val + 1 + 1) n with hl' | hl'
    · rw [Nat.mod_eq_of_lt hl'] at this; omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at this; omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show 1 < n by omega)]
      at this
    omega

/-- **A small ear of a convex polygon in a box.** `n ≥ 3` points forming a convex
chain inside a `w × h` box have three distinct ones spanning area at most
`2 (w + h)² / n²`. -/
theorem exists_small_triangle_of_convexChain {n : ℕ} (hn : 3 ≤ n) {x : Fin n → Point2D}
    (hc : ConvexChain x) {x₀ y₀ w h : ℝ}
    (hbox : ∀ i, x₀ ≤ (x i).x ∧ (x i).x ≤ x₀ + w ∧ y₀ ≤ (x i).y ∧ (x i).y ≤ y₀ + h) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ (2 * (w + h)) ^ 2 / (2 * n ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨σ, hσ, hconv⟩ := hc.exists_seq hn
  obtain ⟨i, hi⟩ := exists_small_ear (x ∘ σ) (l1_perimeter_le hn hconv fun i => hbox (σ i))
  obtain ⟨d1, d2, d3⟩ := fin_three_consecutive hn i
  exact ⟨σ i, σ (i + 1), σ (i + 1 + 1), hσ.ne d1, hσ.ne d3, hσ.ne d2, hi⟩

end ComputationalGeometry
