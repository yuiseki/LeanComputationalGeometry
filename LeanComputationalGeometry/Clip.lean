import LeanComputationalGeometry.ExactRational
import LeanComputationalGeometry.Triangle
import LeanComputationalGeometry.ExactHull
import Mathlib.Analysis.Convex.Join

/-!
# Clipping a convex hull by a half-plane

For a set `S` of points and the closed half-plane `H = {x | 0 ≤ orient a b x}`,

`convexHull S ∩ H = convexHull (S⁺ ∪ C)` (`convexHull_inter_halfPlane`)

where `S⁺ = S ∩ H` and `C` is the set of crossing points `clipCross a b y z` of the boundary line
with the segments `[y, z]`, `y ∈ S⁺`, `z ∈ S \ H`. This is the correctness of half-plane clipping
of a convex polygon given by its vertices (a V-representation), the step of Sutherland–Hodgman
clipping, with no convexity or ordering assumption on `S`.

The proof uses that the crossing point is a perspective map in each argument: it sends a segment
of first arguments (`clipCross_segment_left`) or of second arguments (`clipCross_segment_right`)
into the segment between the crossings. So the crossing of a hull point of `S⁺` with a hull point
of `S \ H` is a convex combination of the crossings in `C`, and every point of `convexHull S ∩ H`
lies between a hull point of `S⁺` and such a crossing.

`clipQ` computes the generating set exactly in `ℚ` (`convexHull_clipQ`), and `clipManyQ` clips by
several half-planes in turn, so clipping by the edges of a convex polygon intersects two convex
polygons (`convexHull_clipManyQ`). The output is a generating set of the intersection, not its
vertex ring: points inside it and repeated points are kept, so its size can grow quadratically per
clip; reducing it to the extreme points is not done here.
-/

namespace ComputationalGeometry

open Set Point2D

/-- Where the segment `[y, z]` crosses the line `a b`. -/
noncomputable def clipCross (a b y z : Point2D) : Point2D :=
  (orient a b y - orient a b z)⁻¹ • (orient a b y • z - orient a b z • y)

section Real

variable {a b : Point2D}

theorem clipCross_x (y z : Point2D) : (clipCross a b y z).x =
    (orient a b y * z.x - orient a b z * y.x) / (orient a b y - orient a b z) := by
  simp only [clipCross, x_smul, x_sub]; ring

theorem clipCross_y (y z : Point2D) : (clipCross a b y z).y =
    (orient a b y * z.y - orient a b z * y.y) / (orient a b y - orient a b z) := by
  simp only [clipCross, y_smul, y_sub]; ring

/-- Orientation is affine along a segment, written with the two weights. -/
theorem orient_comb (a b u v : Point2D) {α β : ℝ} (h : α + β = 1) :
    orient a b (α • u + β • v) = α * orient a b u + β * orient a b v := by
  obtain rfl : α = 1 - β := by linarith
  exact orient_lineMap a b u v β

/-- The crossing lies on the line. -/
theorem orient_clipCross {y z : Point2D} (h : orient a b y ≠ orient a b z) :
    orient a b (clipCross a b y z) = 0 := by
  have h' : orient a b y - orient a b z ≠ 0 := sub_ne_zero.mpr h
  have ex := clipCross_x (a := a) (b := b) y z
  have ey := clipCross_y (a := a) (b := b) y z
  set fy := orient a b y with hfy
  set fz := orient a b z with hfz
  rw [orient_def a b (clipCross a b y z), ex, ey]
  field_simp
  rw [hfy, hfz]; simp only [orient_def]; ring

/-- The crossing lies on the segment. -/
theorem clipCross_mem_segment {y z : Point2D} (hy : 0 ≤ orient a b y) (hz : orient a b z < 0) :
    clipCross a b y z ∈ segment ℝ y z := by
  have hd : 0 < orient a b y - orient a b z := by linarith
  refine ⟨-orient a b z / (orient a b y - orient a b z), orient a b y / (orient a b y - orient a b z),
    div_nonneg (by linarith) hd.le, div_nonneg hy hd.le, by field_simp; ring, ?_⟩
  apply Point2D.ext <;> simp only [x_add, y_add, x_smul, y_smul, clipCross_x, clipCross_y] <;>
    field_simp <;> ring

/-- A point on the line is its own crossing. -/
theorem clipCross_of_orient_eq_zero {y z : Point2D} (hy : orient a b y = 0) (hz : orient a b z < 0) :
    clipCross a b y z = y := by
  have hz' : orient a b z ≠ 0 := hz.ne
  apply Point2D.ext <;> simp only [clipCross_x, clipCross_y, hy] <;> field_simp <;> ring

/-- The crossing is a perspective map in its first argument. -/
theorem clipCross_segment_left {y₁ y₂ z : Point2D} (h₁ : 0 ≤ orient a b y₁) (h₂ : 0 ≤ orient a b y₂)
    (hz : orient a b z < 0) {y : Point2D} (hy : y ∈ segment ℝ y₁ y₂) :
    clipCross a b y z ∈ segment ℝ (clipCross a b y₁ z) (clipCross a b y₂ z) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hy
  obtain rfl : α = 1 - β := by linarith
  have hf := orient_lineMap a b y₁ y₂ β
  have hd : 0 < (1 - β) * orient a b y₁ + β * orient a b y₂ - orient a b z := by nlinarith
  have hd₁ : 0 < orient a b y₁ - orient a b z := by linarith
  have hd₂ : 0 < orient a b y₂ - orient a b z := by linarith
  refine ⟨(1 - β) * (orient a b y₁ - orient a b z) /
      ((1 - β) * orient a b y₁ + β * orient a b y₂ - orient a b z),
    β * (orient a b y₂ - orient a b z) /
      ((1 - β) * orient a b y₁ + β * orient a b y₂ - orient a b z),
    div_nonneg (mul_nonneg hα hd₁.le) hd.le, div_nonneg (mul_nonneg hβ hd₂.le) hd.le, ?_, ?_⟩
  · field_simp; ring
  · apply Point2D.ext <;>
      simp only [x_add, y_add, x_smul, y_smul, clipCross_x, clipCross_y, hf] <;>
      field_simp <;> ring

/-- The crossing is a perspective map in its second argument. -/
theorem clipCross_segment_right {p n₁ n₂ : Point2D} (hp : 0 ≤ orient a b p) (h₁ : orient a b n₁ < 0)
    (h₂ : orient a b n₂ < 0) {n : Point2D} (hn : n ∈ segment ℝ n₁ n₂) :
    clipCross a b p n ∈ segment ℝ (clipCross a b p n₁) (clipCross a b p n₂) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hn
  obtain rfl : α = 1 - β := by linarith
  have hf := orient_lineMap a b n₁ n₂ β
  have hd : 0 < orient a b p - ((1 - β) * orient a b n₁ + β * orient a b n₂) := by
    nlinarith [mul_nonneg hα (sub_nonneg.2 (le_max_left (orient a b n₁) (orient a b n₂))),
      mul_nonneg hβ (sub_nonneg.2 (le_max_right (orient a b n₁) (orient a b n₂))), max_lt h₁ h₂]
  have hd₁ : 0 < orient a b p - orient a b n₁ := by linarith
  have hd₂ : 0 < orient a b p - orient a b n₂ := by linarith
  refine ⟨(1 - β) * (orient a b p - orient a b n₁) /
      (orient a b p - ((1 - β) * orient a b n₁ + β * orient a b n₂)),
    β * (orient a b p - orient a b n₂) /
      (orient a b p - ((1 - β) * orient a b n₁ + β * orient a b n₂)),
    div_nonneg (mul_nonneg hα hd₁.le) hd.le, div_nonneg (mul_nonneg hβ hd₂.le) hd.le, ?_, ?_⟩
  · field_simp; ring
  · apply Point2D.ext <;>
      simp only [x_add, y_add, x_smul, y_smul, clipCross_x, clipCross_y, hf] <;>
      field_simp <;> ring

end Real

end ComputationalGeometry

namespace ComputationalGeometry

open Set Point2D

/-- The generators of `convexHull S ∩ H`: the points of `S` in `H` and the crossings. -/
def clipGen (a b : Point2D) (S : Set Point2D) : Set Point2D :=
  {x | x ∈ S ∧ 0 ≤ orient a b x} ∪
    {c | ∃ y ∈ S, ∃ z ∈ S, 0 ≤ orient a b y ∧ orient a b z < 0 ∧ clipCross a b y z = c}

theorem convex_neg_side (a b : Point2D) : Convex ℝ {x | orient a b x < 0} := by
  intro x hx y hy α β hα hβ hαβ
  show orient a b _ < 0
  rw [orient_comb a b x y hαβ]
  have hx : orient a b x < 0 := hx
  have hy : orient a b y < 0 := hy
  nlinarith [mul_nonneg hα (sub_nonneg.2 (le_max_left (orient a b x) (orient a b y))),
    mul_nonneg hβ (sub_nonneg.2 (le_max_right (orient a b x) (orient a b y))), max_lt hx hy]

/-- **Half-plane clipping of a convex hull.** -/
theorem convexHull_inter_halfPlane (a b : Point2D) (S : Set Point2D) :
    convexHull ℝ S ∩ {x | 0 ≤ orient a b x} = convexHull ℝ (clipGen a b S) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hfx⟩
    have hfx : 0 ≤ orient a b x := hfx
    set K := convexHull ℝ (clipGen a b S) with hKdef
    have hKc : Convex ℝ K := convex_convexHull ℝ _
    have hgen : ∀ g ∈ clipGen a b S, g ∈ K := fun g hg => subset_convexHull ℝ _ hg
    have hKH : ∀ k ∈ K, 0 ≤ orient a b k := by
      intro k hk
      refine convexHull_min ?_ (convex_left a b) hk
      rintro g (⟨-, hg⟩ | ⟨y, -, z, -, h1, h2, rfl⟩)
      · exact hg
      · exact (orient_clipCross (by linarith)).ge
    -- the crossing of a point of `K` with a point of `S` outside `H` is in `K`
    have step1 : ∀ y ∈ K, ∀ z ∈ S, orient a b z < 0 → clipCross a b y z ∈ K := by
      intro y hy z hzS hfz
      have hT : Convex ℝ {y | 0 ≤ orient a b y ∧ clipCross a b y z ∈ K} := by
        rintro y₁ ⟨h₁, k₁⟩ y₂ ⟨h₂, k₂⟩ α β hα hβ hαβ
        refine ⟨?_, hKc.segment_subset k₁ k₂
          (clipCross_segment_left h₁ h₂ hfz ⟨α, β, hα, hβ, hαβ, rfl⟩)⟩
        show 0 ≤ orient a b _
        rw [orient_comb a b y₁ y₂ hαβ]; positivity
      have hsub : clipGen a b S ⊆ {y | 0 ≤ orient a b y ∧ clipCross a b y z ∈ K} := by
        rintro g (⟨hgS, hg⟩ | ⟨y', hy', z', hz', h1, h2, rfl⟩)
        · exact ⟨hg, hgen _ (Or.inr ⟨g, hgS, z, hzS, hg, hfz, rfl⟩)⟩
        · have h0 : orient a b (clipCross a b y' z') = 0 := orient_clipCross (by linarith)
          refine ⟨h0.ge, ?_⟩
          rw [clipCross_of_orient_eq_zero h0 hfz]
          exact hgen _ (Or.inr ⟨y', hy', z', hz', h1, h2, rfl⟩)
      exact (convexHull_min hsub hT hy).2
    -- and so is its crossing with a hull point of `S \ H`
    have step2 : ∀ p ∈ K, ∀ n ∈ convexHull ℝ {z | z ∈ S ∧ orient a b z < 0},
        orient a b n < 0 ∧ clipCross a b p n ∈ K := by
      intro p hp n hn
      have hT : Convex ℝ {n | orient a b n < 0 ∧ clipCross a b p n ∈ K} := by
        rintro n₁ ⟨h₁, k₁⟩ n₂ ⟨h₂, k₂⟩ α β hα hβ hαβ
        exact ⟨convex_neg_side a b h₁ h₂ hα hβ hαβ, hKc.segment_subset k₁ k₂
          (clipCross_segment_right (hKH p hp) h₁ h₂ ⟨α, β, hα, hβ, hαβ, rfl⟩)⟩
      refine convexHull_min ?_ hT hn
      rintro z ⟨hzS, hz⟩
      exact ⟨hz, step1 p hp z hzS hz⟩
    by_cases hneg : {z | z ∈ S ∧ orient a b z < 0}.Nonempty
    · by_cases hpos : {z | z ∈ S ∧ 0 ≤ orient a b z}.Nonempty
      · have hS : S = {z | z ∈ S ∧ 0 ≤ orient a b z} ∪ {z | z ∈ S ∧ orient a b z < 0} := by
          ext z
          constructor
          · intro hz
            rcases le_or_gt 0 (orient a b z) with h | h
            · exact Or.inl ⟨hz, h⟩
            · exact Or.inr ⟨hz, h⟩
          · rintro (⟨hz, -⟩ | ⟨hz, -⟩) <;> exact hz
        rw [hS, convexHull_union hpos hneg, mem_convexJoin] at hx
        obtain ⟨p, hp, n, hn, hxs⟩ := hx
        have hpK : p ∈ K := convexHull_mono (fun z hz => Or.inl hz) hp
        obtain ⟨hfn, hcK⟩ := step2 p hpK n hn
        have hfp := hKH p hpK
        obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hxs
        obtain rfl : α = 1 - β := by linarith
        have hfx' := hfx
        rw [orient_lineMap] at hfx'
        refine hKc.segment_subset hpK hcK ?_
        rcases hfp.lt_or_eq with hfp' | hfp'
        · refine ⟨1 - β * (orient a b p - orient a b n) / orient a b p,
            β * (orient a b p - orient a b n) / orient a b p, ?_,
            div_nonneg (mul_nonneg hβ (by linarith)) hfp'.le, by ring, ?_⟩
          · rw [sub_nonneg, div_le_one hfp']; nlinarith
          · have hd : orient a b p - orient a b n ≠ 0 := by linarith
            have hp0 : orient a b p ≠ 0 := hfp'.ne'
            apply Point2D.ext <;>
              simp only [x_add, y_add, x_smul, y_smul, clipCross_x, clipCross_y] <;>
              field_simp <;> ring
        · rw [← hfp'] at hfx'
          have hβ0 : β = 0 := by nlinarith
          subst hβ0
          simpa using left_mem_segment ℝ p (clipCross a b p n)
      · have hsub : S ⊆ {x | orient a b x < 0} :=
          fun z hz => not_le.mp (fun h => hpos ⟨z, hz, h⟩)
        exact absurd hfx (not_le.mpr (convexHull_min hsub (convex_neg_side a b) hx))
    · have hsub : S ⊆ clipGen a b S :=
        fun z hz => Or.inl ⟨hz, le_of_not_gt (fun h => hneg ⟨z, hz, h⟩)⟩
      exact convexHull_mono hsub hx
  · refine convexHull_min ?_ ((convex_convexHull ℝ S).inter (convex_left a b))
    rintro g (⟨hgS, hg⟩ | ⟨y, hy, z, hz, h1, h2, rfl⟩)
    · exact ⟨subset_convexHull ℝ _ hgS, hg⟩
    · exact ⟨(convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ _ hy)
        (subset_convexHull ℝ _ hz) (clipCross_mem_segment h1 h2),
        (orient_clipCross (by linarith)).ge⟩

end ComputationalGeometry

/-! ## The exact algorithm -/

namespace ComputationalGeometry

open Set Point2D

/-- The crossing point, in `ℚ`. -/
def clipCrossQ (a b y z : QPoint) : QPoint :=
  let fy := orientQ a b y
  let fz := orientQ a b z
  ⟨(fy * z.x - fz * y.x) / (fy - fz), (fy * z.y - fz * y.y) / (fy - fz)⟩

theorem clipCrossQ_toPoint2D (a b y z : QPoint) :
    (clipCrossQ a b y z).toPoint2D =
      clipCross a.toPoint2D b.toPoint2D y.toPoint2D z.toPoint2D := by
  apply Point2D.ext <;>
    simp only [clipCross_x, clipCross_y, orient_toPoint2D_Q, QPoint.x_toPoint2D,
      QPoint.y_toPoint2D, clipCrossQ] <;> push_cast <;> rfl

/-- The points of a list of rational points. -/
def ptSetQ (A : List QPoint) : Set Point2D := {p | ∃ s ∈ A, s.toPoint2D = p}

/-- One half-plane clip, as a generating set. -/
def clipQ (A : List QPoint) (a b : QPoint) : List QPoint :=
  A.filter (fun x => decide (0 ≤ orientQ a b x)) ++
    A.flatMap (fun y => if 0 ≤ orientQ a b y then
      (A.filter (fun z => decide (orientQ a b z < 0))).map (clipCrossQ a b y) else [])

theorem ptSetQ_clipQ (A : List QPoint) (a b : QPoint) :
    ptSetQ (clipQ A a b) = clipGen a.toPoint2D b.toPoint2D (ptSetQ A) := by
  ext p
  simp only [ptSetQ, clipQ, clipGen, List.mem_append, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨s, (⟨hs, h⟩ | ⟨y, hy, hs⟩), rfl⟩
    · exact Or.inl ⟨⟨s, hs, rfl⟩, by rw [orient_toPoint2D_Q]; exact_mod_cast h⟩
    · split_ifs at hs with h
      · obtain ⟨z, hzf, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hz, h2⟩ := List.mem_filter.mp hzf
        have h2 : orientQ a b z < 0 := of_decide_eq_true h2
        refine Or.inr ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, ?_, ?_, (clipCrossQ_toPoint2D a b y z).symm⟩
        · rw [orient_toPoint2D_Q]; exact_mod_cast h
        · rw [orient_toPoint2D_Q]; exact_mod_cast h2
      · simp at hs
  · rintro (⟨⟨s, hs, rfl⟩, h⟩ | ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, h1, h2, rfl⟩)
    · exact ⟨s, Or.inl ⟨hs, by rw [orient_toPoint2D_Q] at h; exact_mod_cast h⟩, rfl⟩
    · rw [orient_toPoint2D_Q] at h1 h2
      have h1' : 0 ≤ orientQ a b y := by exact_mod_cast h1
      have h2' : orientQ a b z < 0 := by exact_mod_cast h2
      refine ⟨clipCrossQ a b y z, Or.inr ⟨y, hy, ?_⟩, clipCrossQ_toPoint2D a b y z⟩
      rw [ite_eq_left h1']
      exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, decide_eq_true h2'⟩, rfl⟩

/-- **Exact half-plane clipping.** -/
theorem convexHull_clipQ (A : List QPoint) (a b : QPoint) :
    convexHull ℝ (ptSetQ (clipQ A a b)) =
      convexHull ℝ (ptSetQ A) ∩ {x | 0 ≤ orient a.toPoint2D b.toPoint2D x} := by
  rw [ptSetQ_clipQ, convexHull_inter_halfPlane]

/-- Clip by several half-planes in turn. -/
def clipManyQ (A : List QPoint) (E : List (QPoint × QPoint)) : List QPoint :=
  E.foldl (fun acc e => clipQ acc e.1 e.2) A

/-- **Clipping by several half-planes** gives their intersection with the hull. -/
theorem convexHull_clipManyQ (A : List QPoint) (E : List (QPoint × QPoint)) :
    convexHull ℝ (ptSetQ (clipManyQ A E)) =
      convexHull ℝ (ptSetQ A) ∩ {x | ∀ e ∈ E, 0 ≤ orient e.1.toPoint2D e.2.toPoint2D x} := by
  induction E generalizing A with
  | nil => simp [clipManyQ]
  | cons e E ih =>
    show convexHull ℝ (ptSetQ (clipManyQ (clipQ A e.1 e.2) E)) = _
    rw [ih, convexHull_clipQ]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    tauto

/-- The edges of an integer ring, as pairs of rational points. -/
def ringEdgesQ (H : List IPoint) : List (QPoint × QPoint) :=
  (List.range H.length).map fun k => ((getPt H k).toQ, (getPt H (nextIdx H.length k)).toQ)

theorem halfPlanes_eq_ringEdgesQ (H : List IPoint) :
    (toRawPolygon H).halfPlanes =
      {x | ∀ e ∈ ringEdgesQ H, 0 ≤ orient e.1.toPoint2D e.2.toPoint2D x} := by
  ext x
  simp only [RawPolygon.halfPlanes, ringEdgesQ, mem_ofPred_eq, List.mem_map, List.mem_range,
    forall_exists_index, and_imp]
  constructor
  · rintro h e k hk rfl
    have hk' : k < (toRawPolygon H).n := by rw [toRawPolygon_n]; exact hk
    have := h ⟨k, hk'⟩
    rwa [toRawPolygon_vertex_eq, toRawPolygon_vertex_eq, toRawPolygon_next_val'] at this
  · intro h i
    have hi : i.val < H.length := by have := i.isLt; have := toRawPolygon_n H; omega
    rw [toRawPolygon_vertex_eq, toRawPolygon_vertex_eq, toRawPolygon_next_val']
    have := h _ i.val hi rfl
    simpa only [toPoint2D_toQ] using this

/-- **Intersection of convex polygons.** Clipping the rational points `A` by the edges of a ring
`B` that turns left everywhere with every vertex on the left of every edge (e.g. a hull ring
returned by `monotoneChainI`) generates `convexHull A ∩ convexHull B`. -/
theorem convexHull_clipManyQ_ring (A : List QPoint) (B : List IPoint)
    (hLC : (toRawPolygon B).LocallyConvex) (hV : (toRawPolygon B).VerticesLeft)
    (hn : 0 < B.length) :
    convexHull ℝ (ptSetQ (clipManyQ A (ringEdgesQ B))) =
      convexHull ℝ (ptSetQ A) ∩ convexHull ℝ (ptSet B) := by
  rw [convexHull_clipManyQ, ← halfPlanes_eq_ringEdgesQ,
    RawPolygon.halfPlanes_eq_convexHull hLC hV (by rw [toRawPolygon_n]; exact hn),
    range_toRawPolygon]

end ComputationalGeometry
