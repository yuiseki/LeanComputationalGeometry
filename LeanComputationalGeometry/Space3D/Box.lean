import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Axis-aligned bounding boxes in any dimension

`IBox d` is an integer box `lo, hi : Fin d → ℤ` in `d` dimensions (`d = 3` for space). Proved:

* membership (`IBox.Mem`, decidable);
* the intersection test: two boxes share an integer point exactly when, on every axis, both are
  nonempty and their intervals overlap (`IBox.intersects_iff_overlapTest`); for nonempty boxes the
  nonemptiness conditions drop out (`IBox.intersects_iff_overlap`). Degenerate case recorded: the
  bare overlap condition `∀ i, lo₁ i ≤ hi₂ i ∧ lo₂ i ≤ hi₁ i` alone is *not* enough when a box is
  empty (`lo i > hi i`); see `Examples/Space3D.lean`;
* the bounding box of a nonempty list `p :: l` contains every point of the list (`mem_bbox`) and is
  the least such box: every box containing the points contains it, coordinatewise and as a point
  set (`bbox_least`, `bbox_subset`);
* the real-valued version via Mathlib's `Set.Icc` on `Fin d → ℝ`: `toSet`, integer membership is
  real membership (`mem_toSet_iff`), and two real boxes `Set.Icc` meet iff the axis conditions hold
  (`Icc_inter_Icc_nonempty_iff`), in particular the integer test decides the real intersection
  (`toSet_inter_nonempty_iff`).
-/

namespace ComputationalGeometry

/-- An integer axis-aligned box in `d` dimensions. -/
structure IBox (d : ℕ) where
  lo : Fin d → ℤ
  hi : Fin d → ℤ

namespace IBox

variable {d : ℕ}

/-- The integer point `p` is in the closed box `B`. -/
def Mem (B : IBox d) (p : Fin d → ℤ) : Prop := ∀ i, B.lo i ≤ p i ∧ p i ≤ B.hi i

instance (B : IBox d) (p : Fin d → ℤ) : Decidable (B.Mem p) := by unfold Mem; infer_instance

/-- The box has a point on every axis. -/
def Nonempty (B : IBox d) : Prop := ∀ i, B.lo i ≤ B.hi i

/-- Two boxes share an integer point. -/
def Intersects (B C : IBox d) : Prop := ∃ p, B.Mem p ∧ C.Mem p

/-- The axis-by-axis intersection test. -/
def OverlapTest (B C : IBox d) : Prop :=
  ∀ i, B.lo i ≤ B.hi i ∧ C.lo i ≤ C.hi i ∧ B.lo i ≤ C.hi i ∧ C.lo i ≤ B.hi i

instance (B C : IBox d) : Decidable (B.OverlapTest C) := by unfold OverlapTest; infer_instance

/-- Two boxes share a point exactly when the axis-by-axis test holds. -/
theorem intersects_iff_overlapTest (B C : IBox d) : B.Intersects C ↔ B.OverlapTest C := by
  constructor
  · rintro ⟨p, hB, hC⟩ i
    have := hB i; have := hC i
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro h
    refine ⟨fun i => max (B.lo i) (C.lo i), fun i => ?_, fun i => ?_⟩ <;>
    · dsimp only; have := h i; refine ⟨?_, ?_⟩ <;> omega

/-- For nonempty boxes, they meet exactly when their intervals overlap on every axis. -/
theorem intersects_iff_overlap {B C : IBox d} (hB : B.Nonempty) (hC : C.Nonempty) :
    B.Intersects C ↔ ∀ i, B.lo i ≤ C.hi i ∧ C.lo i ≤ B.hi i := by
  rw [intersects_iff_overlapTest]
  exact forall_congr' fun i => ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hB i, hC i, h.1, h.2⟩⟩

/-- `B` is contained in `C` as a set of integer points. -/
def Subset (B C : IBox d) : Prop := ∀ p, B.Mem p → C.Mem p

end IBox

/-! ## Bounding box of a nonempty list -/

/-- The lower corner of the bounding box of `p :: l`. -/
def bboxLo {d : ℕ} (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (i : Fin d) : ℤ :=
  l.foldr (fun q m => min (q i) m) (p i)

/-- The upper corner of the bounding box of `p :: l`. -/
def bboxHi {d : ℕ} (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (i : Fin d) : ℤ :=
  l.foldr (fun q m => max (q i) m) (p i)

/-- The bounding box of the nonempty list `p :: l`. -/
def bbox {d : ℕ} (p : Fin d → ℤ) (l : List (Fin d → ℤ)) : IBox d := ⟨bboxLo p l, bboxHi p l⟩

section BBox

variable {d : ℕ}

theorem bboxLo_le (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (i : Fin d) :
    ∀ q ∈ p :: l, bboxLo p l i ≤ q i := by
  induction l with
  | nil => simp [bboxLo]
  | cons r l ih =>
    intro q hq
    simp only [bboxLo, List.foldr_cons] at ih ⊢
    simp only [List.mem_cons] at hq ih
    rcases hq with rfl | rfl | hq
    · exact (min_le_right _ _).trans (ih _ (Or.inl rfl))
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih _ (Or.inr hq))

theorem le_bboxHi (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (i : Fin d) :
    ∀ q ∈ p :: l, q i ≤ bboxHi p l i := by
  induction l with
  | nil => simp [bboxHi]
  | cons r l ih =>
    intro q hq
    simp only [bboxHi, List.foldr_cons] at ih ⊢
    simp only [List.mem_cons] at hq ih
    rcases hq with rfl | rfl | hq
    · exact (ih _ (Or.inl rfl)).trans (le_max_right _ _)
    · exact le_max_left _ _
    · exact (ih _ (Or.inr hq)).trans (le_max_right _ _)

/-- The lower corner is attained by a point of the list. -/
theorem exists_bboxLo_eq (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (i : Fin d) :
    ∃ q ∈ p :: l, q i = bboxLo p l i := by
  induction l with
  | nil => exact ⟨p, by simp, rfl⟩
  | cons r l ih =>
    obtain ⟨q, hq, hqi⟩ := ih
    simp only [bboxLo, List.foldr_cons] at hqi ⊢
    rcases le_total (r i) (List.foldr (fun q m => min (q i) m) (p i) l) with h | h
    · exact ⟨r, by simp, (min_eq_left h).symm⟩
    · refine ⟨q, ?_, by rw [min_eq_right h, hqi]⟩
      simp only [List.mem_cons] at hq ⊢; tauto

/-- The upper corner is attained by a point of the list. -/
theorem exists_bboxHi_eq (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (i : Fin d) :
    ∃ q ∈ p :: l, q i = bboxHi p l i := by
  induction l with
  | nil => exact ⟨p, by simp, rfl⟩
  | cons r l ih =>
    obtain ⟨q, hq, hqi⟩ := ih
    simp only [bboxHi, List.foldr_cons] at hqi ⊢
    rcases le_total (r i) (List.foldr (fun q m => max (q i) m) (p i) l) with h | h
    · refine ⟨q, ?_, by rw [max_eq_right h, hqi]⟩
      simp only [List.mem_cons] at hq ⊢; tauto
    · exact ⟨r, by simp, (max_eq_left h).symm⟩

/-- The bounding box contains every point of the list. -/
theorem mem_bbox (p : Fin d → ℤ) (l : List (Fin d → ℤ)) :
    ∀ q ∈ p :: l, (bbox p l).Mem q :=
  fun q hq i => ⟨bboxLo_le p l i q hq, le_bboxHi p l i q hq⟩

/-- The bounding box is the least box containing the points, coordinatewise. -/
theorem bbox_least (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (B : IBox d)
    (hB : ∀ q ∈ p :: l, B.Mem q) (i : Fin d) :
    B.lo i ≤ (bbox p l).lo i ∧ (bbox p l).hi i ≤ B.hi i := by
  obtain ⟨q, hq, hqi⟩ := exists_bboxLo_eq p l i
  obtain ⟨q', hq', hqi'⟩ := exists_bboxHi_eq p l i
  show B.lo i ≤ bboxLo p l i ∧ bboxHi p l i ≤ B.hi i
  rw [← hqi, ← hqi']
  exact ⟨(hB q hq i).1, (hB q' hq' i).2⟩

/-- The bounding box is contained, as a point set, in every box containing the points. -/
theorem bbox_subset (p : Fin d → ℤ) (l : List (Fin d → ℤ)) (B : IBox d)
    (hB : ∀ q ∈ p :: l, B.Mem q) : (bbox p l).Subset B := by
  intro r hr i
  have := bbox_least p l B hB i
  have := hr i
  constructor <;> omega

end BBox

/-! ## Real boxes -/

namespace IBox

variable {d : ℕ}

/-- The real closed box `Set.Icc lo hi ⊆ Fin d → ℝ`. -/
def toSet (B : IBox d) : Set (Fin d → ℝ) := Set.Icc (fun i => (B.lo i : ℝ)) (fun i => B.hi i)

theorem mem_toSet_iff (B : IBox d) (p : Fin d → ℤ) :
    (fun i => (p i : ℝ)) ∈ B.toSet ↔ B.Mem p := by
  simp only [toSet, Set.mem_Icc, Pi.le_def, Mem, Int.cast_le]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

end IBox

/-- Two real boxes meet exactly when, on every axis, both are nonempty and their intervals
overlap. -/
theorem Icc_inter_Icc_nonempty_iff {d : ℕ} (a b c e : Fin d → ℝ) :
    (Set.Icc a b ∩ Set.Icc c e).Nonempty ↔
      ∀ i, a i ≤ b i ∧ c i ≤ e i ∧ a i ≤ e i ∧ c i ≤ b i := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, Pi.le_def]
  simp only [Pi.sup_apply, Pi.inf_apply, sup_le_iff, le_inf_iff]
  exact forall_congr' fun i => by tauto

/-- The integer test decides whether the real boxes meet. -/
theorem IBox.toSet_inter_nonempty_iff {d : ℕ} (B C : IBox d) :
    (B.toSet ∩ C.toSet).Nonempty ↔ B.OverlapTest C := by
  rw [IBox.toSet, IBox.toSet, Icc_inter_Icc_nonempty_iff]
  simp only [Int.cast_le, IBox.OverlapTest]

end ComputationalGeometry
