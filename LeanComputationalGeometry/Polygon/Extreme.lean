import LeanComputationalGeometry.Polygon.ConvexRegion
import LeanComputationalGeometry.Polygon.TwoEars
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Join

/-!
# Vertices of a strictly convex polygon are the extreme points of its hull

For a strictly convex ring `P` with at least three vertices, the functional
`f x = orient vᵢ vᵢ₊₁ x + orient vᵢ₋₁ vᵢ x` vanishes at `vᵢ` and is positive at every other
vertex (`supportFn_pos`). It supports the hull at `vᵢ` and nowhere else (`eq_of_supportFn_eq_zero`),
so

* `vertex_notMem_convexHull_sdiff`: no vertex is a convex combination of the others (the vertices
  are convexly independent);
* `extremePoints_convexHull`: the extreme points of the convex hull of the vertices are exactly the
  vertices.

Mathlib's `extremePoints_convexHull_subset` gives one inclusion for any set; strict convexity gives
the other.
-/

namespace ComputationalGeometry

open Set Point2D

namespace RawPolygon

variable {P : RawPolygon}

theorem next_ne_prev (h3 : 3 ≤ P.n) (i : Fin P.n) : P.next i ≠ P.prev i := by
  intro h; have e := congrArg Fin.val h; rw [val_next_eq_ite, val_prev_eq_ite] at e
  have := i.isLt; split_ifs at e <;> omega

/-- The supporting functional at vertex `i`: the sum of the orientations with respect to the two
edges at `i`. -/
noncomputable def supportFn (P : RawPolygon) (i : Fin P.n) (x : Point2D) : ℝ :=
  orient (P.vertex i) (P.vertex (P.next i)) x + orient (P.vertex (P.prev i)) (P.vertex i) x

theorem supportFn_self (i : Fin P.n) : P.supportFn i (P.vertex i) = 0 := by
  simp only [supportFn, orient, cross, x_sub, y_sub]; ring

theorem supportFn_lineMap (i : Fin P.n) (x y : Point2D) (t : ℝ) :
    P.supportFn i ((1 - t) • x + t • y) = (1 - t) * P.supportFn i x + t * P.supportFn i y := by
  simp only [supportFn, orient_lineMap]; ring

/-- The supporting functional is positive at every other vertex. -/
theorem supportFn_pos (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) {i j : Fin P.n} (hj : j ≠ i) :
    0 < P.supportFn i (P.vertex j) := by
  have hpi : P.next (P.prev i) = i := P.next_prev i
  unfold supportFn
  by_cases h1 : j = P.next i
  · subst h1
    have e : orient (P.vertex i) (P.vertex (P.next i)) (P.vertex (P.next i)) = 0 := by
      simp only [orient, cross, x_sub, y_sub]; ring
    have := hSC (P.prev i) (P.next i) (next_ne_prev h3 i) (by rw [hpi]; exact hj)
    rw [hpi] at this; rw [e]; linarith
  by_cases h2 : j = P.prev i
  · subst h2
    have e : orient (P.vertex (P.prev i)) (P.vertex i) (P.vertex (P.prev i)) = 0 := by
      simp only [orient, cross, x_sub, y_sub]; ring
    have := hSC i (P.prev i) (prev_ne_self h3 i) (fun h => next_ne_prev h3 i h.symm)
    rw [e]; linarith
  have a := hSC i j hj h1
  have b := hSC (P.prev i) j h2 (by rw [hpi]; exact hj)
  rw [hpi] at b; linarith

theorem supportFn_nonneg_of_mem_convexHull (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) (i : Fin P.n)
    {x : Point2D} (hx : x ∈ convexHull ℝ (Set.range P.vertex)) : 0 ≤ P.supportFn i x := by
  have hc : Convex ℝ {x | 0 ≤ P.supportFn i x} := by
    intro x hx y hy α β hα hβ hαβ
    obtain rfl : α = 1 - β := by linarith
    show 0 ≤ P.supportFn i _
    rw [supportFn_lineMap]; have := hx.out; have := hy.out; nlinarith
  refine convexHull_min ?_ hc hx
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = i
  · subst hj; rw [mem_ofPred_eq, supportFn_self]
  · exact (supportFn_pos hSC h3 hj).le

/-- **No vertex is a convex combination of the others.** -/
theorem vertex_notMem_convexHull_sdiff (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) (i : Fin P.n) :
    P.vertex i ∉ convexHull ℝ (Set.range P.vertex \ {P.vertex i}) := by
  intro hmem
  have hc : Convex ℝ {x | 0 < P.supportFn i x} := by
    intro x hx y hy α β hα hβ hαβ
    obtain rfl : α = 1 - β := by linarith
    show 0 < P.supportFn i _
    rw [supportFn_lineMap]; have := hx.out; have := hy.out
    rcases hβ.lt_or_eq with hβ | hβ
    · nlinarith
    · subst hβ; simpa using hx.out
  have hsub : Set.range P.vertex \ {P.vertex i} ⊆ {x | 0 < P.supportFn i x} := by
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    have hji : j ≠ i := fun h => hj (by rw [h]; rfl)
    exact supportFn_pos hSC h3 hji
  have := convexHull_min hsub hc hmem
  rw [mem_ofPred_eq, supportFn_self] at this
  exact lt_irrefl _ this

/-- The supporting functional vanishes on the hull only at the vertex. -/
theorem eq_of_supportFn_eq_zero (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) (i : Fin P.n)
    {y : Point2D} (hy : y ∈ convexHull ℝ (Set.range P.vertex)) (h0 : P.supportFn i y = 0) :
    y = P.vertex i := by
  have hne : (Set.range P.vertex \ {P.vertex i}).Nonempty := by
    refine ⟨P.vertex (P.next i), ⟨_, rfl⟩, fun h => ?_⟩
    have := supportFn_pos hSC h3 (next_ne_self h3 i)
    rw [show P.vertex (P.next i) = P.vertex i from h, supportFn_self] at this
    exact lt_irrefl _ this
  have hins : Set.range P.vertex = insert (P.vertex i) (Set.range P.vertex \ {P.vertex i}) := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_range_self i)]
  rw [hins, convexHull_insert hne, mem_convexJoin] at hy
  obtain ⟨b, hb, z, hz, hy⟩ := hy
  rw [Set.mem_singleton_iff] at hb; subst hb
  -- `f > 0` on the hull of the other vertices
  have hzpos : 0 < P.supportFn i z := by
    have hc : Convex ℝ {x | 0 < P.supportFn i x} := by
      intro x hx y hy α β hα hβ hαβ
      obtain rfl : α = 1 - β := by linarith
      show 0 < P.supportFn i _
      rw [supportFn_lineMap]; have := hx.out; have := hy.out
      rcases hβ.lt_or_eq with hβ | hβ
      · nlinarith
      · subst hβ; simpa using hx.out
    refine convexHull_min ?_ hc hz
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact supportFn_pos hSC h3 (fun h => hj (by rw [h]; rfl))
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hy
  obtain rfl : α = 1 - β := by linarith
  rw [supportFn_lineMap, supportFn_self] at h0
  have hβ0 : β = 0 := by nlinarith
  subst hβ0; simp

/-- **The extreme points of the hull are exactly the vertices** of a strictly convex polygon. -/
theorem extremePoints_convexHull (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) :
    (convexHull ℝ (Set.range P.vertex)).extremePoints ℝ = Set.range P.vertex := by
  apply Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨i, rfl⟩
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun x₁ h₁ x₂ h₂ hseg => ?_⟩
  have f1 := supportFn_nonneg_of_mem_convexHull hSC h3 i h₁
  have f2 := supportFn_nonneg_of_mem_convexHull hSC h3 i h₂
  obtain ⟨α, β, hα, hβ, hαβ, he⟩ := hseg
  obtain rfl : α = 1 - β := by linarith
  have h0 := congrArg (P.supportFn i) he
  rw [supportFn_lineMap, supportFn_self] at h0
  rcases hβ.lt_or_eq with hβ' | hβ'
  · -- `x₂` carries positive weight, so `f x₂ = 0`
    right
    exact eq_of_supportFn_eq_zero hSC h3 i h₂ (by nlinarith)
  · left
    exact eq_of_supportFn_eq_zero hSC h3 i h₁ (by subst hβ'; linarith)

end RawPolygon

end ComputationalGeometry
