import LeanComputationalGeometry.Extremal.Heilbronn
import LeanComputationalGeometry.Extremal.OrderType

/-!
# Four points in a triangle: `Δ(4) = 1/3`

`Δ(4)`, the largest possible least area of a triangle on four points of a
triangle of area 1, is `1/3`. The lower bound (vertices and centroid) is
`triangle_lowerBound_4`; this file proves the upper bound.

- A point inside the triangle of the other three: the three triangles at the
  inner point add up to the outer one (`inner_le`).
- Convex position (`convex_quad_le`): the argument of Kai Jin (arXiv
  1711.00181, Lemma 1.2). Let `A B C D` be the quadrilateral in
  counterclockwise order and `ABC` an ear no larger than its two neighbouring
  ears `BCD`, `DAB` (the smallest ear is one). Then `D' = A + C − B` lies in
  the triangle `ACD` (its three orientations are `ABC`, `DAB − ABC` and
  `BCD − ABC`), so the parallelogram `A B C D'` lies in the region, and twice
  `ABC` is its area. A parallelogram in a triangle has at most half its area
  (`parallelogram_le`: with `m`, `k` the hexagonal norms
  `(|a| + |b| + |a + b|)/2` of its sides, the three side constraints add up to
  `m + k ≤ 1`, and `|det| ≤ m k`, `abs_det_le_mul`). So in convex position
  the least triangle has at most a quarter of the area, stronger than `1/3`.

Jin's write-up chooses the ear only as "the smallest triangle"; the
containment `D' ∈ ACD` needs the ear's own vertex in the middle, which is how
it is stated here (the smallest ear always qualifies).
-/

namespace ComputationalGeometry.Heilbronn

open Set Point2D

/-- `|det(u, v)| ≤ N(u) N(v)` for the hexagonal norm
`N(a, b) = max(|a|, |b|, |a + b|)`, given as upper bounds `m`, `k`. -/
theorem abs_det_le_mul {a b c d m k : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ m) (hab : |a + b| ≤ m)
    (hc : |c| ≤ k) (hd : |d| ≤ k) (hcd : |c + d| ≤ k) : |a * d - b * c| ≤ m * k := by
  rw [abs_le] at *
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb; obtain ⟨hab1, hab2⟩ := hab
  obtain ⟨hc1, hc2⟩ := hc; obtain ⟨hd1, hd2⟩ := hd; obtain ⟨hcd1, hcd2⟩ := hcd
  have hm : 0 ≤ m := by linarith
  rcases le_total 0 c with hc0 | hc0 <;> rcases le_total 0 d with hd0 | hd0
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha2) hd0, mul_nonneg (sub_nonneg.2 hb2) hc0,
      mul_nonneg (by linarith : 0 ≤ m + a) hd0, mul_nonneg (by linarith : 0 ≤ m + b) hc0,
      mul_nonneg hm (sub_nonneg.2 hcd2)]
  · rcases le_total 0 (c + d) with hs | hs
    · have e : a * d - b * c = -(c + d) * b + d * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.2 hb2), mul_nonneg hs (by linarith : 0 ≤ m + b),
        mul_nonneg (neg_nonneg.2 hd0) (sub_nonneg.2 hab2),
        mul_nonneg (neg_nonneg.2 hd0) (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (sub_nonneg.2 hc2)]
    · have e : a * d - b * c = a * (c + d) - c * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hs) (sub_nonneg.2 ha2),
        mul_nonneg (neg_nonneg.2 hs) (by linarith : 0 ≤ m + a), mul_nonneg hc0 (sub_nonneg.2 hab2),
        mul_nonneg hc0 (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (by linarith : 0 ≤ k + d)]
  · rcases le_total 0 (c + d) with hs | hs
    · have e : a * d - b * c = a * (c + d) - c * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.2 ha2), mul_nonneg hs (by linarith : 0 ≤ m + a),
        mul_nonneg (neg_nonneg.2 hc0) (sub_nonneg.2 hab2),
        mul_nonneg (neg_nonneg.2 hc0) (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (sub_nonneg.2 hd2)]
    · have e : a * d - b * c = -(c + d) * b + d * (a + b) := by ring
      rw [e]
      constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hs) (sub_nonneg.2 hb2),
        mul_nonneg (neg_nonneg.2 hs) (by linarith : 0 ≤ m + b), mul_nonneg hd0 (sub_nonneg.2 hab2),
        mul_nonneg hd0 (by linarith : 0 ≤ m + (a + b)), mul_nonneg hm (by linarith : 0 ≤ k + c)]
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha2) (neg_nonneg.2 hd0),
      mul_nonneg (sub_nonneg.2 hb2) (neg_nonneg.2 hc0), mul_nonneg (by linarith : 0 ≤ m + a) (neg_nonneg.2 hd0),
      mul_nonneg (by linarith : 0 ≤ m + b) (neg_nonneg.2 hc0), mul_nonneg hm (by linarith : 0 ≤ k + (c + d))]

/-- One side of the triangle: a parallelogram on the side `0 ≤ f` with
corner value `p` and side increments `a`, `c` has `p ≥ a⁻ + c⁻`. -/
theorem side_bound {p a c : ℝ} (h1 : 0 ≤ p) (h2 : 0 ≤ p + a) (h3 : 0 ≤ p + c) (h4 : 0 ≤ p + a + c) :
    (|a| - a) / 2 + (|c| - c) / 2 ≤ p := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 c with hc | hc <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hc] <;> linarith

/-- **A parallelogram in the unit triangle has at most half its area.** -/
theorem parallelogram_le {B u v : Point2D} (h1 : B ∈ unitTriangle) (h2 : B + u ∈ unitTriangle)
    (h3 : B + v ∈ unitTriangle) (h4 : B + u + v ∈ unitTriangle) : |cross u v| ≤ 1 / 4 := by
  obtain ⟨p1, q1, r1⟩ := h1
  obtain ⟨p2, q2, r2⟩ := h2
  obtain ⟨p3, q3, r3⟩ := h3
  obtain ⟨p4, q4, r4⟩ := h4
  change 0 ≤ B.x at p1; change 0 ≤ B.y at q1; change B.x + B.y ≤ 1 at r1
  change 0 ≤ (B + u).x at p2; change 0 ≤ (B + u).y at q2; change (B + u).x + (B + u).y ≤ 1 at r2
  change 0 ≤ (B + v).x at p3; change 0 ≤ (B + v).y at q3; change (B + v).x + (B + v).y ≤ 1 at r3
  change 0 ≤ (B + u + v).x at p4; change 0 ≤ (B + u + v).y at q4
  change (B + u + v).x + (B + u + v).y ≤ 1 at r4
  simp only [x_add, y_add] at *
  have s1 := side_bound p1 p2 p3 (by linarith)
  have s2 := side_bound q1 q2 q3 (by linarith)
  have s3 := side_bound (p := 1 - B.x - B.y) (a := -(u.x + u.y)) (c := -(v.x + v.y))
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [abs_neg, abs_neg] at s3
  set m := (|u.x| + |u.y| + |u.x + u.y|) / 2
  set k := (|v.x| + |v.y| + |v.x + v.y|) / 2
  have hsum : m + k ≤ 1 := by simp only [m, k]; linarith
  have t1 := abs_add_le u.x u.y; have t2 := abs_add_le v.x v.y
  have t3 : |u.x| ≤ |u.y| + |u.x + u.y| := by
    rcases abs_cases u.x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      linarith [le_abs_self u.y, neg_abs_le u.y, le_abs_self (u.x + u.y), neg_abs_le (u.x + u.y)]
  have t4 : |u.y| ≤ |u.x| + |u.x + u.y| := by
    rcases abs_cases u.y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      linarith [le_abs_self u.x, neg_abs_le u.x, le_abs_self (u.x + u.y), neg_abs_le (u.x + u.y)]
  have t5 : |v.x| ≤ |v.y| + |v.x + v.y| := by
    rcases abs_cases v.x with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      linarith [le_abs_self v.y, neg_abs_le v.y, le_abs_self (v.x + v.y), neg_abs_le (v.x + v.y)]
  have t6 : |v.y| ≤ |v.x| + |v.x + v.y| := by
    rcases abs_cases v.y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      linarith [le_abs_self v.x, neg_abs_le v.x, le_abs_self (v.x + v.y), neg_abs_le (v.x + v.y)]
  have hdet := abs_det_le_mul (a := u.x) (b := u.y) (c := v.x) (d := v.y) (m := m) (k := k)
    (by simp only [m]; linarith) (by simp only [m]; linarith) (by simp only [m]; linarith)
    (by simp only [k]; linarith) (by simp only [k]; linarith) (by simp only [k]; linarith)
  have hm : 0 ≤ m := by simp only [m]; positivity
  have hk : 0 ≤ k := by simp only [k]; positivity
  have : m * k ≤ 1 / 4 := by nlinarith [sq_nonneg (m - k)]
  rw [cross]; linarith

/-- **The ear argument.** For a counterclockwise quadrilateral `A B C D` in the
unit triangle whose ear `ABC` is no larger than the neighbouring ears `BCD`
and `DAB`, the ear has `orient ≤ 1/4`, a quarter of the region's. -/
theorem ear_le_quarter {A B C D : Point2D} (hA : A ∈ unitTriangle) (hB : B ∈ unitTriangle)
    (hC : C ∈ unitTriangle) (hD : D ∈ unitTriangle) (hACD : 0 < orient A C D)
    (h2 : orient A B C ≤ orient B C D) (h3 : orient A B C ≤ orient D A B) :
    orient A B C ≤ 1 / 4 := by
  rcases le_or_gt 0 (orient A B C) with h0 | h0
  swap
  · linarith
  set D' := A + C - B
  have hD' : D' ∈ convexHull ℝ {A, C, D} := by
    rw [mem_tri_of_ccw hACD]
    have e1 : orient A C D' = orient A B C := by
      simp only [D', orient_def, x_add, x_sub, y_add, y_sub]; ring
    have e2 : orient C D D' = orient D A B - orient A B C := by
      simp only [D', orient_def, x_add, x_sub, y_add, y_sub]; ring
    have e3 : orient D A D' = orient B C D - orient A B C := by
      simp only [D', orient_def, x_add, x_sub, y_add, y_sub]; ring
    exact ⟨by rw [e1]; exact h0, by rw [e2]; linarith, by rw [e3]; linarith⟩
  have hT : D' ∈ unitTriangle := convexHull_min (by
    intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption) convex_unitTriangle hD'
  have k := parallelogram_le (B := B) (u := A - B) (v := C - B) hB (by simpa using hA)
    (by simpa using hC) (by
      have : B + (A - B) + (C - B) = D' := by simp only [D']; abel
      rw [this]; exact hT)
  have e : orient A B C = -cross (A - B) (C - B) := by
    simp only [orient_def, cross, x_sub, y_sub]; ring
  rw [e]; linarith [neg_abs_le (cross (A - B) (C - B))]

/-- **Convex position.** For a counterclockwise convex quadrilateral `A B C D`
in the unit triangle (all four ears positive), some ear has `orient ≤ 1/4`. -/
theorem convex_quad_le {A B C D : Point2D} (hA : A ∈ unitTriangle) (hB : B ∈ unitTriangle)
    (hC : C ∈ unitTriangle) (hD : D ∈ unitTriangle) (e1 : 0 < orient A B C)
    (e2 : 0 < orient B C D) (e3 : 0 < orient C D A) (e4 : 0 < orient D A B) :
    |orient A B C| ≤ 1 / 4 ∨ |orient B C D| ≤ 1 / 4 ∨ |orient C D A| ≤ 1 / 4 ∨
      |orient D A B| ≤ 1 / 4 := by
  rw [abs_of_pos e1, abs_of_pos e2, abs_of_pos e3, abs_of_pos e4]
  have r3 : 0 < orient A C D := by rw [← orient_rotate]; exact e3
  have r4 : 0 < orient B D A := by rw [← orient_rotate]; exact e4
  have r1 : 0 < orient C A B := by rw [← orient_rotate]; exact e1
  have r2 : 0 < orient D B C := by rw [← orient_rotate]; exact e2
  -- the ear at `B`, `C`, `D` or `A`, whichever is no larger than its neighbours
  have eB := fun h2 h3 => ear_le_quarter hA hB hC hD r3 h2 h3
  have eC := fun h2 h3 => ear_le_quarter hB hC hD hA r4 h2 h3
  have eD := fun h2 h3 => ear_le_quarter hC hD hA hB r1 h2 h3
  have eA := fun h2 h3 => ear_le_quarter hD hA hB hC r2 h2 h3
  rcases le_total (orient A B C) (orient B C D) with h12 | h21
  · rcases le_total (orient A B C) (orient D A B) with h14 | h41
    · exact Or.inl (eB h12 h14)
    · rcases le_total (orient D A B) (orient C D A) with h43 | h34
      · exact Or.inr (Or.inr (Or.inr (eA h41 h43)))
      · exact Or.inr (Or.inr (Or.inl (eD h34 (h34.trans (h41.trans h12)))))
  · rcases le_total (orient B C D) (orient C D A) with h23 | h32
    · exact Or.inr (Or.inl (eC h23 h21))
    · rcases le_total (orient C D A) (orient D A B) with h34 | h43
      · exact Or.inr (Or.inr (Or.inl (eD h34 h32)))
      · exact Or.inr (Or.inr (Or.inr (eA (h43.trans (h32.trans h21)) h43)))

/-- **An inner point.** If `l` is in the counterclockwise triangle `i j k`,
one of the three triangles at `l` has `orient ≤ 1/3`. -/
theorem inner_le {i j k l : Point2D} (hi : i ∈ unitTriangle) (hj : j ∈ unitTriangle)
    (hk : k ∈ unitTriangle) (h1 : 0 ≤ orient i j l) (h2 : 0 ≤ orient j k l)
    (h3 : 0 ≤ orient k i l) :
    |orient i j l| ≤ 1 / 3 ∨ |orient j k l| ≤ 1 / 3 ∨ |orient k i l| ≤ 1 / 3 := by
  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
  have hsum : orient i j l + orient j k l + orient k i l = orient i j k := by
    simp only [orient_def]; ring
  have hbig := area_le_of_unitTriangle hi hj hk
  have := le_abs_self (orient i j k)
  by_contra h; push Not at h
  linarith [h.1, h.2.1, h.2.2]

theorem le_of_spread {b : ℝ} {x : Fin 4 → Point2D} (h : IsSpread unitTriangle b x) {i j k : Fin 4}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {c : ℝ} (hc : |orient (x i) (x j) (x k)| ≤ c) :
    b ≤ c / 2 := by
  have := h.2 i j k hij hjk hik
  rw [heilbronnArea_eq_orient] at this
  linarith

set_option hygiene false in
/-- Signs of the orientations of four points, from the four basic ones. -/
local macro "osign" : tactic =>
  `(tactic| (simp only [orient_def] at k1 k2 k3 k4 ⊢; ring_nf at k1 k2 k3 k4 ⊢; linarith))

/-- **`Δ(4) ≤ 1/3`.** -/
theorem triangle_upperBound_4 : UpperBound unitTriangle 4 ((1 / 3) / 2) := by
  intro b x h
  have deg : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → orient (x i) (x j) (x k) = 0 →
      b ≤ (1 / 3) / 2 := fun i j k hij hjk hik h0 =>
    (le_of_spread h hij hjk hik (c := 0) (by rw [h0, abs_zero])).trans (by norm_num)
  by_cases d1 : orient (x 0) (x 1) (x 2) = 0
  · exact deg 0 1 2 (by decide) (by decide) (by decide) d1
  by_cases d2 : orient (x 0) (x 1) (x 3) = 0
  · exact deg 0 1 3 (by decide) (by decide) (by decide) d2
  by_cases d3 : orient (x 0) (x 2) (x 3) = 0
  · exact deg 0 2 3 (by decide) (by decide) (by decide) d3
  by_cases d4 : orient (x 1) (x 2) (x 3) = 0
  · exact deg 1 2 3 (by decide) (by decide) (by decide) d4
  have rel := orient_four (x 0) (x 1) (x 2) (x 3)
  have T := h.1
  rcases lt_or_gt_of_ne d1 with k1 | k1 <;> rcases lt_or_gt_of_ne d2 with k2 | k2 <;>
    rcases lt_or_gt_of_ne d3 with k3 | k3 <;> rcases lt_or_gt_of_ne d4 with k4 | k4
  -- the sixteen sign patterns, in order (− first); two are impossible
  all_goals first
    | (exfalso; linarith)
    | skip
  · rcases convex_quad_le (T 0) (T 3) (T 2) (T 1) (by osign) (by osign) (by osign) (by osign)
      with r | r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 2) (T 3) (T 1) (T 0) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 3) (T 2) (T 1) (T 0) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases convex_quad_le (T 0) (T 2) (T 3) (T 1) (by osign) (by osign) (by osign) (by osign)
      with r | r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 0) (T 3) (T 2) (T 1) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases convex_quad_le (T 0) (T 2) (T 1) (T 3) (by osign) (by osign) (by osign) (by osign)
      with r | r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 1) (T 3) (T 0) (T 2) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 1) (T 3) (T 2) (T 0) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases convex_quad_le (T 0) (T 3) (T 1) (T 2) (by osign) (by osign) (by osign) (by osign)
      with r | r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 0) (T 3) (T 1) (T 2) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases convex_quad_le (T 0) (T 1) (T 3) (T 2) (by osign) (by osign) (by osign) (by osign)
      with r | r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 3) (T 2) (T 0) (T 1) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases inner_le (l := x 2) (T 3) (T 0) (T 1) (by osign) (by osign) (by osign)
      with r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)
  · rcases convex_quad_le (T 0) (T 1) (T 2) (T 3) (by osign) (by osign) (by osign) (by osign)
      with r | r | r | r <;> exact (le_of_spread h (by decide) (by decide) (by decide) r).trans
        (by norm_num)

/-- **`Δ(4) = 1/3`** (areas relative to the unit triangle of area `1/2`). -/
theorem triangle_eq_4 :
    LowerBound unitTriangle 4 ((1 / 3) / 2) ∧ UpperBound unitTriangle 4 ((1 / 3) / 2) :=
  ⟨triangle_lowerBound_4, triangle_upperBound_4⟩

/-- **Convex position gives at most a quarter.** Four points of the unit
triangle forming a counterclockwise convex quadrilateral in the order
`x 0, x 1, x 2, x 3` span a triangle of at most a quarter of its area. -/
theorem triangle_convex_le {b : ℝ} {x : Fin 4 → Point2D} (h : IsSpread unitTriangle b x)
    (e1 : 0 < orient (x 0) (x 1) (x 2)) (e2 : 0 < orient (x 1) (x 2) (x 3))
    (e3 : 0 < orient (x 2) (x 3) (x 0)) (e4 : 0 < orient (x 3) (x 0) (x 1)) :
    b ≤ (1 / 4) / 2 := by
  rcases convex_quad_le (h.1 0) (h.1 1) (h.1 2) (h.1 3) e1 e2 e3 e4 with r | r | r | r <;>
    exact le_of_spread h (by decide) (by decide) (by decide) r

/-- The quarter is attained: the parallelogram with vertices `(0, 0)`,
`(1/2, 0)`, `(1/2, 1/2)`, `(0, 1/2)`. -/
theorem triangle_convex_example :
    IsSpread unitTriangle ((1 / 4) / 2)
      ![Point2D.mk 0 0, Point2D.mk (1 / 2) 0, Point2D.mk (1 / 2) (1 / 2), Point2D.mk 0 (1 / 2)] := by
  refine ⟨fun i => ?_, fun i j k hij hjk hik => ?_⟩
  · fin_cases i <;> norm_num [unitTriangle, Point2D.mk]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [heilbronnArea, Point2D.mk] <;>
      norm_num [abs_of_pos, abs_of_neg]

end ComputationalGeometry.Heilbronn
