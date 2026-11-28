import LeanComputationalGeometry.ExactEarClip
import LeanComputationalGeometry.Polygon.Convex
import LeanComputationalGeometry.Polygon.EraseVertex
import LeanComputationalGeometry.ExactSort

/-!
# Exact convex hulls: a certificate checker and Andrew's monotone chain

`checkHullI S H` checks, on integer coordinates, that `H` is the convex hull of the point list `S`:

* `H = []` and `S = []`;
* `H = [a]`, `a ∈ S`, every point of `S` is `a`;
* `H = [a, b]`, `a ≠ b`, both in `S`, every point of `S` on the segment `a b` (all points
  collinear);
* `H` with three vertices or more, all in `S`, turning strictly left at every vertex, and every
  point of `S` on the left of, or on, every edge of `H`.

`checkHullI_sound` proves that a passing `H` has Mathlib's `convexHull ℝ` of `S` as its own convex
hull, with every vertex taken from `S`; in the polygon case `H` is a convex polygon
(`LocallyConvex`, `VerticesLeft`) whose half-plane region is that hull
(`checkHullI_sound_polygon`). The polygon case rests on `mem_convexHull_of_mem_halfPlanes`.

`monotoneChainI` is Andrew's monotone chain: sort lexicographically (`msortI`, merge sort), drop
adjacent duplicates (`dedupAdj`), build the
lower and upper chains with a stack that pops while the turn is not strictly left.
`convexHullI` runs it and returns the result only when `checkHullI` accepts it, so every hull it
returns is correct (`convexHullI_sound`). That `monotoneChainI` always passes the check, so that
`convexHullI` never fails and the check can be dropped, is proved in `MonotoneChain/Complete.lean`
(`monotoneChainI_valid`, `convexHullI_eq`, `monotoneChainI_correct`).
-/

namespace ComputationalGeometry

/-! ## The checker -/

/-- The entry at `i`, or the origin outside the list. -/
def getPt (H : List IPoint) (i : Nat) : IPoint := H.getD i ⟨0, 0⟩

/-- `H` turns strictly left at every vertex. -/
def turnsLeftI (H : List IPoint) : Bool :=
  (List.range H.length).all fun i =>
    decide (0 < orientI (getPt H (prevIdx H.length i)) (getPt H i) (getPt H (nextIdx H.length i)))

/-- `p` is on the left of, or on, every edge of `H`. -/
def leftOfAllI (H : List IPoint) (p : IPoint) : Bool :=
  (List.range H.length).all fun i =>
    decide (0 ≤ orientI (getPt H i) (getPt H (nextIdx H.length i)) p)

/-- The convex hull certificate check. -/
def checkHullI (S H : List IPoint) : Bool :=
  match H with
  | [] => S.isEmpty
  | [a] => S.contains a && S.all (· == a)
  | [a, b] => a != b && S.contains a && S.contains b && S.all (onSegI ⟨a, b⟩)
  | _ => H.all (S.contains ·) && turnsLeftI H && S.all (leftOfAllI H)

/-! ## Soundness of the checker -/

/-- The points of an integer list, in the plane. -/
def ptSet (S : List IPoint) : Set Point2D := {p | ∃ s ∈ S, s.toPoint2D = p}

theorem range_toRawPolygon (H : List IPoint) :
    Set.range (toRawPolygon H).vertex = ptSet H := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val < H.length := by have := i.isLt; have := toRawPolygon_n H; omega
    exact ⟨H[i.val], List.getElem_mem hi, (toRawPolygon_vertex H i).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    exact ⟨⟨k, by rw [toRawPolygon_n]; exact hk⟩, toRawPolygon_vertex H _⟩

theorem getPt_eq (H : List IPoint) {i : Nat} (hi : i < H.length) : getPt H i = H[i] := by
  simp [getPt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem toRawPolygon_vertex_eq (H : List IPoint) (i : Fin (toRawPolygon H).n) :
    (toRawPolygon H).vertex i = (getPt H i.val).toPoint2D := by
  have hi : i.val < H.length := by have := i.isLt; have := toRawPolygon_n H; omega
  rw [toRawPolygon_vertex, getPt_eq H hi]

theorem toRawPolygon_prev_val (H : List IPoint) (i : Fin (toRawPolygon H).n) :
    ((toRawPolygon H).prev i).val = prevIdx H.length i.val := by
  rw [RawPolygon.val_prev_eq_ite]
  have := toRawPolygon_n H
  simp only [prevIdx, beq_iff_eq]
  split_ifs <;> omega

theorem toRawPolygon_next_val' (H : List IPoint) (i : Fin (toRawPolygon H).n) :
    ((toRawPolygon H).next i).val = nextIdx H.length i.val := by
  rw [RawPolygon.val_next_eq_ite]
  have := toRawPolygon_n H
  simp only [nextIdx, beq_iff_eq]
  split_ifs <;> omega

theorem turnsLeftI_iff (H : List IPoint) :
    turnsLeftI H = true ↔ (toRawPolygon H).LocallyConvex := by
  simp only [turnsLeftI, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    RawPolygon.LocallyConvex, RawPolygon.ConvexVertex, RawPolygon.prevVertex,
    RawPolygon.nextVertex, toRawPolygon_vertex_eq, toRawPolygon_prev_val, toRawPolygon_next_val',
    orient_toPoint2D, Int.cast_pos]
  constructor
  · intro h i
    exact h i.val (by have := i.isLt; have := toRawPolygon_n H; omega)
  · intro h i hi
    exact h ⟨i, by rw [toRawPolygon_n]; exact hi⟩

theorem leftOfAllI_iff (H : List IPoint) (p : IPoint) :
    leftOfAllI H p = true ↔ p.toPoint2D ∈ (toRawPolygon H).halfPlanes := by
  simp only [leftOfAllI, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    RawPolygon.halfPlanes, Set.mem_ofPred_eq, toRawPolygon_vertex_eq, toRawPolygon_next_val',
    orient_toPoint2D]
  constructor
  · intro h i
    exact_mod_cast h i.val (by have := i.isLt; have := toRawPolygon_n H; omega)
  · intro h i hi
    exact_mod_cast h ⟨i, by rw [toRawPolygon_n]; exact hi⟩

private theorem convexHull_eq_of_subset {S H : Set Point2D} (h₁ : H ⊆ S)
    (h₂ : S ⊆ convexHull ℝ H) : convexHull ℝ S = convexHull ℝ H :=
  Set.Subset.antisymm (convexHull_min h₂ (convex_convexHull ℝ H)) (convexHull_mono h₁)

/-- **Soundness, polygon case.** A passing certificate with at least three vertices is a convex
polygon with vertices from `S`, and its half-plane region is the convex hull of `S`. -/
theorem checkHullI_sound_polygon {S H : List IPoint} (h3 : 3 ≤ H.length)
    (h : checkHullI S H = true) :
    (∀ v ∈ H, v ∈ S) ∧ (toRawPolygon H).LocallyConvex ∧ (toRawPolygon H).VerticesLeft ∧
      convexHull ℝ (ptSet S) = convexHull ℝ (ptSet H) ∧
      (toRawPolygon H).halfPlanes = convexHull ℝ (ptSet S) := by
  have hc : H.all (S.contains ·) = true ∧ turnsLeftI H = true ∧ S.all (leftOfAllI H) = true := by
    match H, h3 with
    | _ :: _ :: _ :: _, _ =>
      simp only [checkHullI, Bool.and_eq_true] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨hsub, hturn, hleft⟩ := hc
  have hsub' : ∀ v ∈ H, v ∈ S := by
    simpa [List.all_eq_true] using hsub
  have hLC := (turnsLeftI_iff H).mp hturn
  have hleft' : ∀ s ∈ S, s.toPoint2D ∈ (toRawPolygon H).halfPlanes := by
    intro s hs
    exact (leftOfAllI_iff H s).mp (List.all_eq_true.mp hleft s hs)
  have hn : 0 < (toRawPolygon H).n := by rw [toRawPolygon_n]; omega
  have hSH : ptSet S ⊆ (toRawPolygon H).halfPlanes := by
    rintro _ ⟨s, hs, rfl⟩; exact hleft' s hs
  have hHS : ptSet H ⊆ ptSet S := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hsub' v hv, rfl⟩
  have hVL : (toRawPolygon H).VerticesLeft := by
    intro i j
    have := hSH (hHS (by rw [← range_toRawPolygon]; exact ⟨j, rfl⟩))
    exact this i
  have heq := RawPolygon.convexHull_eq_of_subset_halfPlanes hLC hn
    (by rw [range_toRawPolygon]; exact hHS) hSH
  rw [range_toRawPolygon] at heq
  refine ⟨hsub', hLC, hVL, heq, ?_⟩
  rw [RawPolygon.halfPlanes_eq_convexHull hLC hVL hn, range_toRawPolygon, heq]

/-- **Soundness of the convex hull certificate.** If `checkHullI S H` passes, the vertices of `H`
are points of `S` and `H` has the same convex hull as `S`. -/
theorem checkHullI_sound {S H : List IPoint} (h : checkHullI S H = true) :
    (∀ v ∈ H, v ∈ S) ∧ convexHull ℝ (ptSet S) = convexHull ℝ (ptSet H) := by
  match H, h with
  | [], h =>
    simp only [checkHullI, List.isEmpty_iff] at h
    subst h
    simp [ptSet]
  | [a], h =>
    simp only [checkHullI, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
      beq_iff_eq] at h
    obtain ⟨ha, hall⟩ := h
    refine ⟨by simpa using ha, ?_⟩
    apply convexHull_eq_of_subset
    · rintro _ ⟨v, hv, rfl⟩
      simp only [List.mem_singleton] at hv
      exact ⟨a, ha, hv ▸ rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      apply subset_convexHull
      exact ⟨a, List.mem_singleton_self a, by rw [hall s hs]⟩
  | [a, b], h =>
    simp only [checkHullI, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
      bne_iff_ne] at h
    obtain ⟨⟨⟨-, ha⟩, hb⟩, hall⟩ := h
    refine ⟨by simp [ha, hb], ?_⟩
    have hpair : ptSet [a, b] = {a.toPoint2D, b.toPoint2D} := by
      ext p; simp [ptSet, eq_comm]
    apply convexHull_eq_of_subset
    · rw [hpair]
      rintro _ (rfl | rfl)
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [hpair, convexHull_pair]
      exact (onSegI_iff ⟨a, b⟩ s).mpr (hall s hs)
  | _ :: _ :: _ :: _, h =>
    obtain ⟨h1, -, -, h2, -⟩ := checkHullI_sound_polygon (by simp) h
    exact ⟨h1, h2⟩

/-! ## Andrew's monotone chain -/

/-- Push `p` on the stack (top first), popping while the last two stacked points and `p` do not
turn strictly left. -/
def popPush : List IPoint → IPoint → List IPoint
  | b :: a :: rest, p => if orientI a b p ≤ 0 then popPush (a :: rest) p else p :: b :: a :: rest
  | st, p => p :: st

/-- One chain of the monotone chain algorithm: the stack after pushing every point in order. -/
def halfChainI (ps : List IPoint) : List IPoint := ps.foldl popPush []

/-- Andrew's monotone chain on integer points: the vertices of the convex hull, counterclockwise,
starting from the lexicographically least point; a single point or the two ends of a segment for
degenerate input. -/
def monotoneChainI (S : List IPoint) : List IPoint :=
  let ps := sortedPts S
  match ps with
  | [] => []
  | [a] => [a]
  | _ =>
    (halfChainI ps).reverse.dropLast ++ (halfChainI ps.reverse).reverse.dropLast

/-- The certified convex hull: the monotone chain's output, returned only when the certificate
check accepts it. -/
def convexHullI (S : List IPoint) : Option (List IPoint) :=
  let H := monotoneChainI S
  if checkHullI S H then some H else none

/-- Every hull returned by `convexHullI` is correct. -/
theorem convexHullI_sound {S H : List IPoint} (h : convexHullI S = some H) :
    (∀ v ∈ H, v ∈ S) ∧ convexHull ℝ (ptSet S) = convexHull ℝ (ptSet H) ∧ checkHullI S H = true := by
  dsimp only [convexHullI] at h
  split_ifs at h with hc
  cases h
  exact ⟨(checkHullI_sound hc).1, (checkHullI_sound hc).2, hc⟩

/-- **Point in a convex polygon.** Against a certified hull with at least three vertices, the
exact `O(n)` test `leftOfAllI` decides membership in the convex hull of the input. -/
theorem leftOfAllI_iff_mem_convexHull {S H : List IPoint} (h3 : 3 ≤ H.length)
    (hc : checkHullI S H = true) (p : IPoint) :
    leftOfAllI H p = true ↔ p.toPoint2D ∈ convexHull ℝ (ptSet S) := by
  rw [leftOfAllI_iff, (checkHullI_sound_polygon h3 hc).2.2.2.2]

end ComputationalGeometry
