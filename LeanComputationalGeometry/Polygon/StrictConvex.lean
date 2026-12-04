import LeanComputationalGeometry.Polygon.Convex
import LeanComputationalGeometry.Polygon.EraseVertex
import Mathlib.Analysis.Convex.Between

/-!
# Strictly convex polygons are simple and counterclockwise

`StrictlyConvex P`: every vertex not on an edge lies strictly on the left of that edge.

* `cone_no_opposite`: at a strict left turn, no point strictly between two points of the cone on
  the left of both edges is the apex: the cone (angle `< π`) meets a line through its apex in a
  ray;
* `strictlyConvex_of`: a ring that turns strictly left at every vertex
  (`LocallyConvex`), has every vertex on the left of, or on, every edge (`VerticesLeft`) and has
  pairwise distinct vertices is strictly convex. Of three distinct collinear vertices one would
  lie strictly between the others, inside its own cone — impossible. Without distinct vertices
  this fails: the square traversed twice (`Examples.Hull.squareTwice_not_simple`);
* `StrictlyConvex.isSimple`: a strictly convex ring with at least three vertices is simple;
* `StrictlyConvex.signedArea2_pos`: and counterclockwise, since its shoelace sum is the sum of
  the fan triangles' orientations from vertex `0`, each positive (`signedArea2_eq_fan`).
-/

namespace ComputationalGeometry

open Set Point2D

/-- At a strict left turn `a → y → b`, the apex `y` is not strictly between two distinct points on
the left of both edges. -/
theorem cone_no_opposite {a y b p q : Point2D} (hturn : 0 < orient a y b)
    (hp₁ : 0 ≤ orient a y p) (hp₂ : 0 ≤ orient y b p) (hq₁ : 0 ≤ orient a y q)
    (hq₂ : 0 ≤ orient y b q) (hpq : p ≠ q) (hy : y ∈ openSegment ℝ p q) : False := by
  obtain ⟨s₁, t₁, hs₁, ht₁, rfl⟩ := cone_of_orient_nonneg hturn hp₁ hp₂
  obtain ⟨s₂, t₂, hs₂, ht₂, rfl⟩ := cone_of_orient_nonneg hturn hq₁ hq₂
  obtain ⟨α, β, hα, hβ, hαβ, hmid⟩ := hy
  set U := a - y
  set W := b - y
  have hD : 0 < W.x * U.y - W.y * U.x := by
    simp only [orient, cross, x_sub, y_sub, U, W] at hturn ⊢; nlinarith
  -- `α (s₁ U + t₁ W) + β (s₂ U + t₂ W) = 0`
  have ex : (α * s₁ + β * s₂) * U.x + (α * t₁ + β * t₂) * W.x = 0 := by
    have := congrArg Point2D.x hmid
    simp only [x_add, x_smul] at this
    have hab : α * y.x + β * y.x = y.x := by rw [← add_mul, hαβ, one_mul]
    linear_combination this - hab
  have ey : (α * s₁ + β * s₂) * U.y + (α * t₁ + β * t₂) * W.y = 0 := by
    have := congrArg Point2D.y hmid
    simp only [y_add, y_smul] at this
    have hab : α * y.y + β * y.y = y.y := by rw [← add_mul, hαβ, one_mul]
    linear_combination this - hab
  have hA : (α * s₁ + β * s₂) * (W.x * U.y - W.y * U.x) = 0 := by
    linear_combination W.x * ey - W.y * ex
  have hB : (α * t₁ + β * t₂) * (W.x * U.y - W.y * U.x) = 0 := by
    linear_combination U.y * ex - U.x * ey
  have hA' := (mul_eq_zero.mp hA).resolve_right hD.ne'
  have hB' := (mul_eq_zero.mp hB).resolve_right hD.ne'
  have : s₁ = 0 ∧ s₂ = 0 ∧ t₁ = 0 ∧ t₂ = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hα.le hs₁, mul_nonneg hβ.le hs₂,
      mul_nonneg hα.le ht₁, mul_nonneg hβ.le ht₂]
  obtain ⟨rfl, rfl, rfl, rfl⟩ := this
  exact hpq rfl

namespace RawPolygon

variable {P : RawPolygon}

/-- Every vertex not on an edge lies strictly on the left of that edge. -/
def StrictlyConvex (P : RawPolygon) : Prop :=
  ∀ i j, j ≠ i → j ≠ P.next i → 0 < orient (P.vertex i) (P.vertex (P.next i)) (P.vertex j)

/-- Cyclically changing the first vertex preserves strict convexity. -/
theorem StrictlyConvex.rotate {P : RawPolygon} (hSC : P.StrictlyConvex) :
    P.rotate.StrictlyConvex := by
  intro i j hji hjnext
  change 0 < orient (P.vertex (P.next i))
    (P.vertex (P.next (P.next i))) (P.vertex (P.next j))
  have hji' : P.next j ≠ P.next i := by
    intro h
    exact hji ((finRotate P.n).injective h)
  change j ≠ P.next i at hjnext
  have hjnext' : P.next j ≠ P.next (P.next i) := by
    intro h
    exact hjnext ((finRotate P.n).injective h)
  exact hSC (P.next i) (P.next j) hji' hjnext'

/-- Three distinct collinear points: one lies strictly between the other two. -/
theorem openSegment_of_collinear {x y z : Point2D} (h : Collinear ℝ ({x, y, z} : Set Point2D))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    y ∈ openSegment ℝ x z ∨ z ∈ openSegment ℝ y x ∨ x ∈ openSegment ℝ z y := by
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · left
    have : y ∈ segment ℝ x z := by rw [← affineSegment_eq_segment]; exact h
    exact mem_openSegment_of_ne_left_right hxy hyz.symm this
  · right; left
    have : z ∈ segment ℝ y x := by rw [← affineSegment_eq_segment]; exact h
    exact mem_openSegment_of_ne_left_right hyz hxz this
  · right; right
    have : x ∈ segment ℝ z y := by rw [← affineSegment_eq_segment]; exact h
    exact mem_openSegment_of_ne_left_right hxz.symm hxy.symm this

theorem vertex_next_ne (hLC : P.LocallyConvex) (i : Fin P.n) :
    P.vertex (P.next i) ≠ P.vertex i := by
  intro h
  have := hLC (P.next i)
  simp only [ConvexVertex, prevVertex, nextVertex, prev_next, h] at this
  have e : orient (P.vertex i) (P.vertex i) (P.vertex (P.next (P.next i))) = 0 := by
    simp [orient, cross]
  linarith

/-- A vertex lying strictly between two other vertices contradicts the cone at it. -/
private theorem no_vertex_between (hLC : P.LocallyConvex) (hV : P.VerticesLeft) {k j₁ j₂ : Fin P.n}
    (hne : P.vertex j₁ ≠ P.vertex j₂) (hk : P.vertex k ∈ openSegment ℝ (P.vertex j₁) (P.vertex j₂)) :
    False := by
  have hturn := hLC k
  have h₁ := hV (P.prev k) j₁
  have h₂ := hV k j₁
  have h₃ := hV (P.prev k) j₂
  have h₄ := hV k j₂
  rw [next_prev] at h₁ h₃
  exact cone_no_opposite hturn h₁ h₂ h₃ h₄ hne hk

/-- **Strict convexity.** A ring turning strictly left everywhere, with every vertex on the left of
or on every edge and with pairwise distinct vertices, is strictly convex. -/
theorem strictlyConvex_of (hLC : P.LocallyConvex) (hV : P.VerticesLeft)
    (hinj : Function.Injective P.vertex) : P.StrictlyConvex := by
  intro i j hji hjn
  rcases (hV i j).lt_or_eq with h | h
  · exact h
  · exfalso
    have hcol := (orient_eq_zero_iff_collinear _ _ _).mp h.symm
    have hin : i ≠ P.next i := fun e => vertex_next_ne hLC i (congrArg P.vertex e).symm
    have d₁ : P.vertex i ≠ P.vertex (P.next i) := fun e => hin (hinj e)
    have d₂ : P.vertex i ≠ P.vertex j := fun e => hji (hinj e).symm
    have d₃ : P.vertex (P.next i) ≠ P.vertex j := fun e => hjn (hinj e).symm
    rcases openSegment_of_collinear hcol d₁ d₂ d₃ with h' | h' | h'
    · exact no_vertex_between hLC hV d₂ h'
    · exact no_vertex_between hLC hV d₁.symm h'
    · exact no_vertex_between hLC hV d₃.symm h'

/-! ## Strictly convex rings are simple -/

/-- On a segment whose endpoints are strictly left of a line, every point is strictly left. -/
theorem orient_pos_of_mem_segment {a b c d x : Point2D} (hc : 0 < orient a b c)
    (hd : 0 < orient a b d) (hx : x ∈ segment ℝ c d) : 0 < orient a b x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  have : AffineMap.lineMap c d t = (1 - t) • c + t • d := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]; abel
  rw [this, orient_lineMap]
  rcases eq_or_lt_of_le ht0 with rfl | ht0
  · simpa using hc
  · nlinarith [mul_pos ht0 hd, mul_nonneg (sub_nonneg.mpr ht1) hc.le]

theorem StrictlyConvex.isSimple (hSC : P.StrictlyConvex) (hLC : P.LocallyConvex) (h3 : 3 ≤ P.n) :
    P.IsSimple where
  three_le := h3
  edge_nondegenerate i := (vertex_next_ne hLC i).symm
  adjacent_inter i := by
    have hturn := hLC (P.next i)
    simp only [ConvexVertex, prevVertex, nextVertex, prev_next] at hturn
    simp only [edge, Segment.toSet]
    exact Triangle.segment_inter_segment_eq hturn.ne'
  nonadjacent_disjoint i j hij hnij hnji := by
    simp only [edge, Segment.toSet]
    rw [Set.disjoint_left]
    intro x hx hxj
    have hc := hSC i j hij.symm hnij.symm
    -- `P.next j ≠ P.next i` because `next` is injective and `i ≠ j`
    have hd' : 0 < orient (P.vertex i) (P.vertex (P.next i)) (P.vertex (P.next j)) := by
      apply hSC i (P.next j) hnji
      intro e; exact hij (P.next_injective e).symm
    have hpos := orient_pos_of_mem_segment hc hd' hxj
    have hzero := Segment.orient_eq_zero_of_mem ⟨P.vertex i, P.vertex (P.next i)⟩ hx
    exact absurd hzero hpos.ne'

/-! ## Counterclockwise -/

/-- The shoelace sum is the sum of the fan orientations from any vertex `o`. -/
theorem signedArea2_eq_fan (P : RawPolygon) (o : Point2D) :
    P.signedArea2 = ∑ i, orient o (P.vertex i) (P.vertex (P.next i)) := by
  have hshift : ∑ i, cross (P.vertex (P.next i)) o = ∑ i, cross (P.vertex i) o :=
    Equiv.sum_comp (finRotate P.n) (fun i => cross (P.vertex i) o)
  have hsplit : ∀ i, orient o (P.vertex i) (P.vertex (P.next i)) =
      cross (P.vertex i) (P.vertex (P.next i)) - cross (P.vertex i) o +
        cross (P.vertex (P.next i)) o := by
    intro i; simp only [orient, cross, x_sub, y_sub]; ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, signedArea2]
  ring

/-- **A strictly convex ring is counterclockwise.** -/
theorem StrictlyConvex.signedArea2_pos (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) :
    0 < P.signedArea2 := by
  set z : Fin P.n := ⟨0, by omega⟩
  rw [signedArea2_eq_fan P (P.vertex z)]
  have hterm : ∀ i, 0 ≤ orient (P.vertex z) (P.vertex i) (P.vertex (P.next i)) := by
    intro i
    by_cases h0 : i = z
    · subst h0; simp [orient, cross]
    by_cases h1 : P.next i = z
    · rw [h1]; simp [orient, cross]
    rw [← orient_rotate]
    exact (hSC i z (Ne.symm h0) (Ne.symm h1)).le
  set one : Fin P.n := ⟨1, by omega⟩
  have hone : 0 < orient (P.vertex z) (P.vertex one) (P.vertex (P.next one)) := by
    rw [← orient_rotate]
    apply hSC one z
    · intro e; simp [Fin.ext_iff, z, one] at e
    · intro e
      have := congrArg Fin.val e
      rw [val_next_eq_ite] at this
      simp only [one, z] at this
      split_ifs at this; omega
  exact lt_of_lt_of_le hone
    (Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ one))

theorem StrictlyConvex.isCCW (hSC : P.StrictlyConvex) (h3 : 3 ≤ P.n) : P.IsCCW :=
  hSC.signedArea2_pos h3

end RawPolygon

end ComputationalGeometry
