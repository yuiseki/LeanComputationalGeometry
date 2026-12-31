import LeanComputationalGeometry.ExactEarClip
import LeanComputationalGeometry.SimplifySimple

/-!
# Example: simplifying a simple polygon makes it cross itself

The ring `(2,3) (1,0) (0,0) (0,2) (1,1)` is simple. Douglas–Peucker with tolerance `1` drops only `(1,0)`,
which is `3 / √13 ≈ 0.83` away from the chord from `(2,3)` to `(0,0)`. That chord passes on the other side of
`(1,1)` and crosses the edge from `(0,2)` to `(1,1)`.
-/

namespace ComputationalGeometry.Examples

open Simplify

/-- A simple polygon with five vertices. -/
def notch : List IPoint := [⟨2, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 1⟩]

/-- What is left of it. -/
def notchSimplified : List IPoint := [⟨2, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 1⟩]

theorem notch_isSimple : (toRawPolygon notch).IsSimple := (isSimpleI_iff _).mpr (by decide)

theorem notchSimplified_not_isSimple : ¬(toRawPolygon notchSimplified).IsSimple := fun h =>
  absurd ((isSimpleI_iff _).mp h) (by decide)

private noncomputable def V : ℕ → Point2D := (toRawPolygon notch).around

private theorem V0 : V 0 = Point2D.mk 2 3 := by
  simp [V, RawPolygon.around, toRawPolygon, notch, RawPolygon.ofList, IPoint.toPoint2D]
private theorem V1 : V 1 = Point2D.mk 1 0 := by
  simp [V, RawPolygon.around, toRawPolygon, notch, RawPolygon.ofList, IPoint.toPoint2D]
private theorem V2 : V 2 = Point2D.mk 0 0 := by
  simp [V, RawPolygon.around, toRawPolygon, notch, RawPolygon.ofList, IPoint.toPoint2D]
private theorem V3 : V 3 = Point2D.mk 0 2 := by
  simp [V, RawPolygon.around, toRawPolygon, notch, RawPolygon.ofList, IPoint.toPoint2D]
private theorem V4 : V 4 = Point2D.mk 1 1 := by
  simp [V, RawPolygon.around, toRawPolygon, notch, RawPolygon.ofList, IPoint.toPoint2D]
private theorem V5 : V 5 = Point2D.mk 2 3 := by
  simp [V, RawPolygon.around, toRawPolygon, notch, RawPolygon.ofList, IPoint.toPoint2D]

private theorem sq_eq {a b p : Point2D} {t : ℝ} (ht : clamp01 (projParam a b p) = t) :
    segSqDist a b p = (p.x - (a.x + t * (b.x - a.x))) ^ 2 + (p.y - (a.y + t * (b.y - a.y))) ^ 2 := by
  rw [segSqDist, closestOnSeg, ht, sqDist]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Point2D.x_add, Point2D.y_add,
    Point2D.x_smul, Point2D.y_smul, Point2D.x_sub, Point2D.y_sub]
  ring

local macro "param" : tactic =>
  `(tactic| (norm_num [clamp01, projParam, ComputationalGeometry.dot, sqDist]))

private theorem d051 : chordSqDist V 0 5 1 = 10 := by
  rw [chordSqDist, V0, V5, V1, sq_eq (t := 0) (by param)]; norm_num
private theorem d052 : chordSqDist V 0 5 2 = 13 := by
  rw [chordSqDist, V0, V5, V2, sq_eq (t := 0) (by param)]; norm_num
private theorem d053 : chordSqDist V 0 5 3 = 5 := by
  rw [chordSqDist, V0, V5, V3, sq_eq (t := 0) (by param)]; norm_num
private theorem d054 : chordSqDist V 0 5 4 = 5 := by
  rw [chordSqDist, V0, V5, V4, sq_eq (t := 0) (by param)]; norm_num
private theorem d021 : chordSqDist V 0 2 1 = 9 / 13 := by
  rw [chordSqDist, V0, V2, V1, sq_eq (t := 11 / 13) (by param)]; norm_num
private theorem d253 : chordSqDist V 2 5 3 = 16 / 13 := by
  rw [chordSqDist, V2, V5, V3, sq_eq (t := 6 / 13) (by param)]; norm_num
private theorem d254 : chordSqDist V 2 5 4 = 1 / 13 := by
  rw [chordSqDist, V2, V5, V4, sq_eq (t := 5 / 13) (by param)]; norm_num
private theorem d354 : chordSqDist V 3 5 4 = 9 / 5 := by
  rw [chordSqDist, V3, V5, V4, sq_eq (t := 1 / 5) (by param)]; norm_num

private theorem kept_adjacent (i : ℕ) : kept (chordSqDist V) (1 ^ 2) i (i + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have := lt_of_mem_kept _ hm
  omega

/-- **What tolerance `1` keeps.** -/
theorem ringKept_notch : ringKept (toRawPolygon notch).around 5 1 = {0, 2, 3, 4} := by
  change ringKept V 5 1 = _
  have k02 : kept (chordSqDist V) (1 ^ 2) 0 2 = ∅ := by
    have f : farthest (chordSqDist V) (1 ^ 2) 0 2 = (0, 1 ^ 2) := by
      norm_num [farthest, between, List.range', scan, d021]
    rw [kept, f, dite_eq_right (by omega)]
  have k35 : kept (chordSqDist V) (1 ^ 2) 3 5 = {4} := by
    have f : farthest (chordSqDist V) (1 ^ 2) 3 5 = (4, 9 / 5) := by
      norm_num [farthest, between, List.range', scan, d354]
    rw [kept, f, dite_eq_left (by omega)]
    change insert 4 (kept _ _ 3 (3 + 1) ∪ kept _ _ 4 (4 + 1)) = _
    rw [kept_adjacent, kept_adjacent]; rfl
  have k25 : kept (chordSqDist V) (1 ^ 2) 2 5 = {3, 4} := by
    have f : farthest (chordSqDist V) (1 ^ 2) 2 5 = (3, 16 / 13) := by
      norm_num [farthest, between, List.range', scan, d253, d254]
    rw [kept, f, dite_eq_left (by omega)]
    change insert 3 (kept _ _ 2 (2 + 1) ∪ kept _ _ 3 5) = _
    rw [kept_adjacent, k35]; rfl
  have k05 : kept (chordSqDist V) (1 ^ 2) 0 5 = {2, 3, 4} := by
    have f : farthest (chordSqDist V) (1 ^ 2) 0 5 = (2, 13) := by
      norm_num [farthest, between, List.range', scan, d051, d052, d053, d054]
    rw [kept, f, dite_eq_left (by omega)]
    change insert 2 (kept _ _ 0 2 ∪ kept _ _ 2 5) = _
    rw [k02, k25]; rfl
  rw [ringKept, k05]

private theorem ring_eq (V : ℕ → Point2D) (T : Finset ℕ) {n : ℕ} (h : T.card = n) (f : Fin n → ℕ)
    (hf : ∀ i, f i ∈ T) (hm : StrictMono f) :
    (⟨T.card, fun i => V (T.orderEmbOfFin rfl i)⟩ : RawPolygon) = ⟨n, fun i => V (f i)⟩ := by
  subst h
  rw [Finset.orderEmbOfFin_unique rfl hf hm]

theorem simplifyRing_notch :
    simplifyRing (toRawPolygon notch).around 5 1 = toRawPolygon notchSimplified := by
  rw [simplifyRing, ring_eq _ _ (n := 4) (by rw [ringKept_notch]; rfl) ![0, 2, 3, 4]
    (by rw [ringKept_notch]; decide) (by decide)]
  change (⟨4, fun i => V (![0, 2, 3, 4] i)⟩ : RawPolygon) = _
  have : (fun i : Fin 4 => V (![0, 2, 3, 4] i)) = (toRawPolygon notchSimplified).vertex := by
    funext i
    fin_cases i
    · change V 0 = IPoint.toPoint2D ⟨2, 3⟩; rw [V0]; simp [IPoint.toPoint2D]
    · change V 2 = IPoint.toPoint2D ⟨0, 0⟩; rw [V2]; simp [IPoint.toPoint2D]
    · change V 3 = IPoint.toPoint2D ⟨0, 2⟩; rw [V3]; simp [IPoint.toPoint2D]
    · change V 4 = IPoint.toPoint2D ⟨1, 1⟩; rw [V4]; simp [IPoint.toPoint2D]
  rw [this]; rfl

/-- **A simple polygon whose simplification is not simple.** -/
theorem simplify_not_isSimple : (toRawPolygon notch).IsSimple ∧
    ¬(simplifyRing (toRawPolygon notch).around (toRawPolygon notch).n 1).IsSimple :=
  ⟨notch_isSimple, fun h => notchSimplified_not_isSimple (simplifyRing_notch ▸ h)⟩

end ComputationalGeometry.Examples
