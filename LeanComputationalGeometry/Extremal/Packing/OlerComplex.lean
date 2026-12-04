import LeanComputationalGeometry.Extremal.Packing.Oler
import LeanComputationalGeometry.Extremal.Packing.OlerPolygon
import LeanComputationalGeometry.Extremal.Packing.SimplicialComplex
import LeanComputationalGeometry.Extremal.Packing.AreaBound
import LeanComputationalGeometry.Extremal.Width
import LeanComputationalGeometry.Extremal.TriangulationFaces
import LeanComputationalGeometry.Polygon.ConvexBoundary
import Mathlib.Topology.GDelta.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Basic

/-! # Oler estimates for finite planar simplicial complexes -/

namespace ComputationalGeometry

open MeasureTheory
open Filter
open scoped Topology

namespace PlanarSimplicialComplex

variable {n : ℕ} {x : Fin n → Point2D} (K : PlanarSimplicialComplex x)

/-- If corresponding points in two finite planar configurations are at
distance at most `ε`, the convex hull of the second configuration lies in the
closed `ε`-thickening of the first hull. This is the set-level stability
statement needed before passing hull area and perimeter estimates through a
general-position perturbation. -/
theorem convexHull_range_subset_cthickening_of_pointwise_close
    {y : Fin n → Point2D} {ε : ℝ}
    (hxy : ∀ i, dist (x i) (y i) ≤ ε) :
    convexHull ℝ (Set.range y) ⊆
      Metric.cthickening ε (convexHull ℝ (Set.range x)) := by
  apply convexHull_min
  · rintro z ⟨i, rfl⟩
    apply Metric.mem_cthickening_of_dist_le (y i) (x i) ε
      (convexHull ℝ (Set.range x))
      (subset_convexHull ℝ (Set.range x) ⟨i, rfl⟩)
    simpa [dist_comm] using hxy i
  · exact (convex_convexHull ℝ (Set.range x)).cthickening ε

/-- Pointwise close finite configurations have convex hulls within closed
`ε`-thickenings of one another in both directions. -/
theorem convexHull_range_mutually_in_cthickening_of_pointwise_close
    {y : Fin n → Point2D} {ε : ℝ}
    (hxy : ∀ i, dist (x i) (y i) ≤ ε) :
    convexHull ℝ (Set.range y) ⊆
        Metric.cthickening ε (convexHull ℝ (Set.range x)) ∧
      convexHull ℝ (Set.range x) ⊆
        Metric.cthickening ε (convexHull ℝ (Set.range y)) := by
  constructor
  · exact convexHull_range_subset_cthickening_of_pointwise_close (x := x) hxy
  · apply convexHull_range_subset_cthickening_of_pointwise_close (x := y) (y := x)
    intro i
    simpa [dist_comm] using hxy i

/-- A point strictly between the endpoints of a face edge can belong only to
faces containing that whole edge. This is the local simplicial consequence
of the geometric-intersection axiom and will let us read incident triangles
from points on either side of an edge. -/
theorem edge_subset_face_of_mem_segment
    {a b : Fin n} (hab : a ≠ b) (he : ({a, b} : Finset (Fin n)) ∈ K.faces)
    {p : Point2D} (hp : p ∈ segment ℝ (x a) (x b))
    (hpa : p ≠ x a) (hpb : p ≠ x b)
    {s : Finset (Fin n)} (hs : s ∈ K.faces)
    (hps : p ∈ simplexHull x s) : ({a, b} : Finset (Fin n)) ⊆ s := by
  classical
  let e : Finset (Fin n) := {a, b}
  have hpair : simplexHull x e = segment ℝ (x a) (x b) := by
    simp [e, simplexHull, Set.image_insert_eq, convexHull_pair]
  have hpe : p ∈ simplexHull x e := by rw [hpair]; exact hp
  let u := e ∩ s
  have hgeom := K.geometric_intersection he hs
  have hpu : p ∈ simplexHull x u := by
    rw [← hgeom]
    exact ⟨hpe, hps⟩
  have husub : u ⊆ e := Finset.inter_subset_left
  have hcardu : u.card ≤ 2 := by
    calc
      u.card ≤ e.card := Finset.card_le_card husub
      _ = 2 := by simp [e, hab]
  have hcardnot : ¬ u.card ≤ 1 := by
    intro hle
    by_cases hz : u.card = 0
    · have hu : u = ∅ := Finset.card_eq_zero.mp hz
      simp [simplexHull, hu] at hpu
    · have hone : u.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
      have hpi : p = x i := by
        rw [hi] at hpu
        simpa [simplexHull] using hpu
      have hie : i ∈ e := (Finset.mem_inter.mp (hi ▸ Finset.mem_singleton_self i)).1
      have hia : i = a ∨ i = b := by simpa [e] using hie
      rcases hia with rfl | rfl
      · exact hpa hpi
      · exact hpb hpi
  have hcardeq : u.card = 2 := by omega
  have hpairSub : e ⊆ u := by
    by_contra hnot
    have hlt := Finset.card_lt_card ⟨husub, hnot⟩
    simp [e, hab] at hlt
    omega
  exact hpairSub.trans (by change e ∩ s ⊆ s; exact Finset.inter_subset_right)

/-- Around an interior point of the realization, a sufficiently small ball
stays in the realization and meets only faces that themselves contain the
point. Finiteness of the face family and closedness of each simplex provide
the uniform neighborhood. -/
theorem exists_ball_inside_realization_avoiding_faces_not_containing
    {p : Point2D} (hp : p ∈ interior K.realization) :
    ∃ r > 0, Metric.ball p r ⊆ K.realization ∧
      ∀ q ∈ Metric.ball p r, ∀ s ∈ K.faces,
        q ∈ simplexHull x s → p ∈ simplexHull x s := by
  classical
  let bad := K.faces.filter fun s => p ∉ simplexHull x s
  let U := ⋃ s ∈ bad, simplexHull x s
  have hclosed : IsClosed U := by
    apply isClosed_biUnion_finset
    intro s hs
    exact (s.finite_toSet.image x).isClosed_convexHull ℝ
  have hpU : p ∉ U := by
    intro hpU
    rcases Set.mem_iUnion.mp hpU with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hsmem, hps⟩
    exact (Finset.mem_filter.mp hsmem).2 hps
  have hopen : IsOpen (interior K.realization ∩ Uᶜ) :=
    isOpen_interior.inter hclosed.isOpen_compl
  have hpin : p ∈ interior K.realization ∩ Uᶜ := ⟨hp, hpU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hpin
  refine ⟨r, hr, ?_, ?_⟩
  · intro q hq
    exact interior_subset (hball hq).1
  · intro q hq s hs hqs
    have hqU : q ∉ U := (hball hq).2
    by_contra hpn
    apply hqU
    apply Set.mem_iUnion.mpr
    refine ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hs, hpn⟩, hqs⟩⟩

/-- Every positive-radius ball around a point on a nondegenerate edge line
contains points on both strict sides of that line. The explicit normal vector
keeps this elementary planar fact available to the local incidence proof. -/
theorem exists_opposite_orientation_points_in_ball
    {a b p : Point2D} (hab : a ≠ b) (hline : orient a b p = 0) {r : ℝ}
    (hr : 0 < r) :
    ∃ qPos qNeg, dist p qPos < r ∧ dist p qNeg < r ∧
      0 < orient a b qPos ∧ orient a b qNeg < 0 := by
  let d := b - a
  let normal : Point2D := Point2D.mk (-d.y) d.x
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcoords : d.x ≠ 0 ∨ d.y ≠ 0 := by
    by_contra h
    have hzero : d.x = 0 ∧ d.y = 0 := by simpa [not_or] using h
    exact hd (Point2D.ext hzero.1 hzero.2)
  have hcross : 0 < cross d normal := by
    have hformula : cross d normal = d.x ^ 2 + d.y ^ 2 := by
      simp [cross, normal, Point2D.mk, Point2D.x, Point2D.y]
      ring
    rw [hformula]
    rcases hcoords with hx | hy <;> positivity
  let δ := r / (2 * (‖normal‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcrossNeg : cross d (-(δ • normal)) = -(δ * cross d normal) := by
    rw [← neg_smul, cross_smul_right]
    ring
  have hstep : δ * ‖normal‖ < r := by
    have hden : 0 < 2 * (‖normal‖ + 1) := by positivity
    have hratio : ‖normal‖ / (2 * (‖normal‖ + 1)) < 1 := by
      apply (div_lt_one₀ hden).2
      nlinarith [norm_nonneg normal]
    have heq : r / (2 * (‖normal‖ + 1)) * ‖normal‖ =
        r * (‖normal‖ / (2 * (‖normal‖ + 1))) := by ring
    change r / (2 * (‖normal‖ + 1)) * ‖normal‖ < r
    rw [heq]
    calc
      r * (‖normal‖ / (2 * (‖normal‖ + 1))) < r * 1 :=
        mul_lt_mul_of_pos_left hratio hr
      _ = r := by ring
  let qPos := p + δ • normal
  let qNeg := p - δ • normal
  have hdistPos : dist p qPos = δ * ‖normal‖ := by
    change dist p (p + δ • normal) = δ * ‖normal‖
    rw [dist_eq_norm]
    rw [show p - (p + δ • normal) = - (δ • normal) by abel, norm_neg]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hdistNeg : dist p qNeg = δ * ‖normal‖ := by
    change dist p (p - δ • normal) = δ * ‖normal‖
    rw [dist_eq_norm]
    rw [show p - (p - δ • normal) = δ • normal by abel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  refine ⟨qPos, qNeg, ?_, ?_, ?_, ?_⟩
  · rw [hdistPos]; exact hstep
  · rw [hdistNeg]; exact hstep
  · have hPos : orient a b qPos = δ * cross d normal := by
      change orient a b (p + δ • normal) = δ * cross d normal
      rw [orient_add, hline, cross_smul_right]
      simp [d]
    rw [hPos]
    exact mul_pos hδ hcross
  · have hNeg : orient a b qNeg = - (δ * cross d normal) := by
      change orient a b (p - δ • normal) = - (δ * cross d normal)
      rw [show p - δ • normal = p + -(δ • normal) by abel,
        orient_add, hline, hcrossNeg]
      simp [d]
    rw [hNeg]
    exact neg_lt_zero.mpr (mul_pos hδ hcross)

/-- A line through two distinct points is closed and has empty interior. The
opposite-side perturbation lemma supplies points off the line in every ball
centered on it. -/
theorem orientationZero_isNowhereDense {a b : Point2D} (hab : a ≠ b) :
    IsNowhereDense {p : Point2D | orient a b p = 0} := by
  have hclosed : IsClosed {p : Point2D | orient a b p = 0} := by
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  apply hclosed.isNowhereDense_iff.mpr
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hline : orient a b p = 0 := by
    have hmem : p ∈ {q : Point2D | orient a b q = 0} :=
      (interior_subset : interior {q : Point2D | orient a b q = 0} ⊆
        {q : Point2D | orient a b q = 0}) hp
    exact hmem
  obtain ⟨qPos, qNeg, hposDist, hnegDist, hpos, hneg⟩ :=
    exists_opposite_orientation_points_in_ball hab hline hr
  have hqball : qPos ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_comm]
    exact hposDist
  have hqline := hball hqball
  have hqmem : qPos ∈ {q : Point2D | orient a b q = 0} :=
    (interior_subset : interior {q : Point2D | orient a b q = 0} ⊆
      {q : Point2D | orient a b q = 0}) hqline
  have hqzero : orient a b qPos = 0 := hqmem
  linarith

/-- A finite family of lines cannot cover any open ball. This local density
fact is the geometric step needed to perturb one point while avoiding all
lines determined by previously chosen pairs. -/
theorem exists_point_in_ball_off_finite_lines {p : Point2D} {r : ℝ} (hr : 0 < r)
    (L : Finset (Point2D × Point2D))
    (hL : ∀ ab ∈ L, ab.1 ≠ ab.2) :
    ∃ q ∈ Metric.ball p r, ∀ ab ∈ L, orient ab.1 ab.2 q ≠ 0 := by
  let bad : Set Point2D := ⋃ ab ∈ L, {q | orient ab.1 ab.2 q = 0}
  have hbad : IsNowhereDense bad := by
    change IsNowhereDense (⋃ ab ∈ L, {q | orient ab.1 ab.2 q = 0})
    apply IsNowhereDense.biUnion
    intro ab hab
    exact orientationZero_isNowhereDense (hL ab hab)
  have hclosed : IsClosed bad := by
    dsimp [bad]
    apply isClosed_biUnion_finset
    intro ab hab
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  have hbadDense : Dense badᶜ :=
    interior_eq_empty_iff_dense_compl.mp (hclosed.isNowhereDense_iff.mp hbad)
  obtain ⟨q, hq⟩ := hbadDense.inter_open_nonempty (Metric.ball p r)
      Metric.isOpen_ball ⟨p, by simpa using hr⟩
  refine ⟨q, hq.1, ?_⟩
  intro ab hab hzero
  apply hq.2
  change q ∈ ⋃ ab ∈ L, {q | orient ab.1 ab.2 q = 0}
  exact Set.mem_iUnion.mpr ⟨ab, Set.mem_iUnion.mpr ⟨hab, hzero⟩⟩

private theorem fin_succ_decompose {n : ℕ} (i : Fin (n + 1)) :
    (∃ j : Fin n, i = j.castSucc) ∨ i = Fin.last n := by
  by_cases hi : i.val < n
  · left
    refine ⟨⟨i.val, hi⟩, ?_⟩
    apply Fin.ext
    rfl
  · right
    apply Fin.ext
    simp only [Fin.val_last]
    omega

/-- Appending one point preserves general position when it avoids the lines
through every pair of previous points. -/
private theorem noThreeCollinear_snoc_of_avoids {n : ℕ} {y : Fin n → Point2D}
    (hy : NoThreeCollinear y) {q : Point2D}
    (havoid : ∀ i j, i ≠ j → orient (y i) (y j) q ≠ 0) :
    NoThreeCollinear (Fin.snoc y q) := by
  intro i j k hij hik hjk
  rcases fin_succ_decompose i with ⟨i', hi⟩ | hi
  · subst i
    rcases fin_succ_decompose j with ⟨j', hj⟩ | hj
    · subst j
      rcases fin_succ_decompose k with ⟨k', hk⟩ | hk
      · subst k
        have hij' : i' ≠ j' := by
          intro heq
          apply hij
          simp [heq]
        have hik' : i' ≠ k' := by
          intro heq
          apply hik
          simp [heq]
        have hjk' : j' ≠ k' := by
          intro heq
          apply hjk
          simp [heq]
        simp only [Fin.snoc_castSucc] at *
        change orient (y i') (y j') (y k') ≠ 0
        exact hy i' j' k' hij' hik' hjk'
      · subst k
        have hij' : i' ≠ j' := by
          intro heq
          apply hij
          simp [heq]
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at *
        change orient (y i') (y j') q ≠ 0
        exact havoid i' j' hij'
    · subst j
      rcases fin_succ_decompose k with ⟨k', hk⟩ | hk
      · subst k
        have hki : k' ≠ i' := by
          intro heq
          apply hik
          simp [heq]
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at *
        change orient (y i') q (y k') ≠ 0
        rw [orient_rotate]
        exact havoid k' i' hki
      · subst k
        exact False.elim (hjk rfl)
  · subst i
    rcases fin_succ_decompose j with ⟨j', hj⟩ | hj
    · subst j
      rcases fin_succ_decompose k with ⟨k', hk⟩ | hk
      · subst k
        have hjk' : j' ≠ k' := by
          intro heq
          apply hjk
          simp [heq]
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at *
        change orient q (y j') (y k') ≠ 0
        rw [← orient_rotate]
        exact havoid j' k' hjk'
      · subst k
        exact False.elim (hik rfl)
    · subst j
      exact False.elim (hij rfl)

/-- Every finite planar configuration can be approximated arbitrarily closely
by an injective configuration with no three collinear points. The construction
chooses each new point in its prescribed ball while avoiding the finitely many
lines determined by earlier points. -/
theorem exists_close_generalPosition_configuration {n : ℕ}
    (x : Fin n → Point2D) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin n → Point2D, Function.Injective y ∧ NoThreeCollinear y ∧
      ∀ i, dist (x i) (y i) < ε := by
  induction n with
  | zero =>
      refine ⟨Fin.elim0, ?_, ?_, ?_⟩
      · intro i j hij
        exact Fin.elim0 i
      · intro i j k hij hik hjk
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      let xPrev : Fin n → Point2D := fun i => x i.castSucc
      obtain ⟨y, hyinj, hy, hyclose⟩ := ih xPrev
      let e : Point2D := Point2D.mk 1 0
      have he : e ≠ 0 := by
        intro h
        have hx := congrArg Point2D.x h
        norm_num [e] at hx
      let pairIdx : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun ij => ij.1 ≠ ij.2
      let pairLines : Finset (Point2D × Point2D) :=
        pairIdx.image fun ij => (y ij.1, y ij.2)
      let pointLines : Finset (Point2D × Point2D) :=
        Finset.univ.image fun i => (y i, y i + e)
      let lines := pairLines ∪ pointLines
      have hlines : ∀ ab ∈ lines, ab.1 ≠ ab.2 := by
        intro ab hab
        rcases Finset.mem_union.mp hab with hab | hab
        · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hab
          exact hyinj.ne (Finset.mem_filter.mp hij).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hab
          intro heq
          apply he
          have heq' : y i = y i + e := by simpa using heq
          calc
            e = y i + e - y i := by abel
            _ = 0 := by rw [← heq']; simp
      obtain ⟨q, hqball, hqavoid⟩ :=
        exists_point_in_ball_off_finite_lines (p := x (Fin.last n)) (r := ε)
          hε lines hlines
      have havoid : ∀ i j, i ≠ j → orient (y i) (y j) q ≠ 0 := by
        intro i j hij
        apply hqavoid (y i, y j)
        apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
      have hqnot : q ∉ Set.range y := by
        rintro ⟨i, hi⟩
        have hnot := hqavoid (y i, y i + e) (by
          apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          exact ⟨i, Finset.mem_univ _, rfl⟩)
        apply hnot
        rw [hi]
        simp
      refine ⟨Fin.snoc y q, Fin.snoc_injective_of_injective hyinj hqnot,
        noThreeCollinear_snoc_of_avoids hy havoid, ?_⟩
      intro i
      induction i using Fin.lastCases with
      | cast i =>
          simpa only [Fin.snoc_castSucc] using hyclose i
      | last =>
          rw [Fin.snoc_last]
          rw [Metric.mem_ball, dist_comm] at hqball
          exact hqball

/-- The linear functional measuring signed displacement from a line direction. -/
noncomputable def olerFlipCrossLinear (v : Point2D) : Point2D →L[ℝ] ℝ :=
  v.x • EuclideanSpace.proj (1 : Fin 2) - v.y • EuclideanSpace.proj (0 : Fin 2)

theorem olerFlipCrossLinear_apply (v p : Point2D) :
    olerFlipCrossLinear v p = cross v p := by
  simp [olerFlipCrossLinear, cross, Point2D.x, Point2D.y]

/-- Each nonclosing side of the strictly convex hull chain supports the full
input configuration. The hull-chain enumeration exposes equality of the two
convex hulls, and convexity extends the vertex-side inequalities to all input
points. -/
theorem hullChain_internal_edge_supports_configuration
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hnoThree : NoThreeCollinear x) :
    ∃ σ : Fin (hullCount x) → Fin n,
      Function.Injective σ ∧
      convexHull ℝ (Set.range (x ∘ σ)) = convexHull ℝ (Set.range x) ∧
      (∀ i : Fin (hullCount x), ∀ hi : i.val + 1 < hullCount x, ∀ k : Fin n,
        0 ≤ orient (x (σ i)) (x (σ ⟨i.val + 1, hi⟩)) (x k)) ∧
      (∀ k : Fin n,
        0 ≤ orient (x (σ ⟨hullCount x - 1,
            by have hh := three_le_hullCount hn hnoThree; omega⟩))
          (x (σ ⟨0, by have hh := three_le_hullCount hn hnoThree; omega⟩)) (x k)) ∧
      StrictlyConvexSeq (x ∘ σ) := by
  obtain ⟨σ, hσ, hchain, hhull⟩ := exists_hull_chain x hn hnoThree
  obtain ⟨τ, hτ, hseq⟩ := ConvexChain.exists_seq (three_le_hullCount hn hnoThree) hchain
  let ρ : Fin (hullCount x) → Fin n := σ ∘ τ
  have hτsurj : Function.Surjective τ := Finite.surjective_of_injective hτ
  have hρrange : Set.range (x ∘ ρ) = Set.range (x ∘ σ) := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨τ i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := hτsurj i
      exact ⟨j, rfl⟩
  have hρhull : convexHull ℝ (Set.range (x ∘ ρ)) = convexHull ℝ (Set.range x) := by
    rw [hρrange, hhull]
  refine ⟨ρ, ?_, hρhull, ?_, ?_, hseq⟩
  · intro i j hij
    exact hτ (hσ hij)
  · intro i hi k
    let j : Fin (hullCount x) := ⟨i.val + 1, hi⟩
    let A := x (ρ i)
    let B := x (ρ j)
    let f := olerFlipCrossLinear (B - A)
    have horient (z : Point2D) : orient A B z = f z - f A := by
      rw [orient_def, ← f.map_sub, olerFlipCrossLinear_apply]
      rfl
    have hside : ∀ l : Fin (hullCount x), 0 ≤ orient A B (x (ρ l)) := by
      intro l
      by_cases hli : l = i
      · subst l
        simp [A, B, orient]
      by_cases hlj : l = j
      · subst l
        simp [A, B, orient]
      · exact le_of_lt (StrictlyConvexSeq.left_of_consecutive_edge
          (x ∘ ρ) hseq hi hli hlj)
    have hvertices : Set.range (x ∘ ρ) ⊆ {z | f A ≤ f z} := by
      rintro z ⟨l, rfl⟩
      have h := hside l
      rw [horient] at h
      change f A ≤ f (x (ρ l))
      exact (sub_nonneg.mp h)
    have hconvexHull : convexHull ℝ (Set.range (x ∘ ρ)) ⊆ {z | f A ≤ f z} :=
      convexHull_min hvertices (convex_halfSpace_ge f.toLinearMap.isLinear (f A))
    have hxHull : x k ∈ convexHull ℝ (Set.range (x ∘ ρ)) := by
      rw [hρhull]
      exact subset_convexHull ℝ _ ⟨k, rfl⟩
    have hfx := hconvexHull hxHull
    change f A ≤ f (x k) at hfx
    change 0 ≤ orient A B (x k)
    rw [horient]
    linarith
  · intro k
    let last : Fin (hullCount x) := ⟨hullCount x - 1, by
      have hh := three_le_hullCount hn hnoThree
      omega⟩
    let first : Fin (hullCount x) := ⟨0, by
      have hh := three_le_hullCount hn hnoThree
      omega⟩
    let A := x (ρ last)
    let B := x (ρ first)
    let f := olerFlipCrossLinear (B - A)
    have horient (z : Point2D) : orient A B z = f z - f A := by
      rw [orient_def, ← f.map_sub, olerFlipCrossLinear_apply]
      rfl
    have hside : ∀ l : Fin (hullCount x), 0 ≤ orient A B (x (ρ l)) := by
      intro l
      by_cases hlast : l = last
      · subst l
        simp [A, B, orient]
      by_cases hfirst : l = first
      · subst l
        simp [A, B, orient]
      · have hlt : l.val < hullCount x - 1 := by
          by_contra hnot
          have heq : l.val = hullCount x - 1 := by omega
          exact hlast (Fin.ext heq)
        have hne : l.val ≠ 0 := by
          intro heq
          exact hfirst (Fin.ext heq)
        exact le_of_lt (StrictlyConvexSeq.left_of_closing_edge
          (x ∘ ρ) hseq (three_le_hullCount hn hnoThree) hlt hne)
    have hvertices : Set.range (x ∘ ρ) ⊆ {z | f A ≤ f z} := by
      rintro z ⟨l, rfl⟩
      have h := hside l
      rw [horient] at h
      change f A ≤ f (x (ρ l))
      exact sub_nonneg.mp h
    have hconvexHull : convexHull ℝ (Set.range (x ∘ ρ)) ⊆ {z | f A ≤ f z} :=
      convexHull_min hvertices (convex_halfSpace_ge f.toLinearMap.isLinear (f A))
    have hxHull : x k ∈ convexHull ℝ (Set.range (x ∘ ρ)) := by
      rw [hρhull]
      exact subset_convexHull ℝ _ ⟨k, rfl⟩
    have hfx := hconvexHull hxHull
    change f A ≤ f (x k) at hfx
    change 0 ≤ orient A B (x k)
    rw [horient]
    linarith

set_option linter.style.haveILetI false in
/-- The cyclic hull-side length sum is stable under pointwise perturbations,
even when the chosen hull vertices differ between the two configurations.
The proof identifies each hull chain's support function with that of the full
configuration, then applies the integral width estimate. -/
theorem generalPosition_hullSideLengthSum_abs_sub_le_of_pointwise_close
    {n : ℕ} (x y : Fin n → Point2D) (hn : 3 ≤ n)
    (hx : NoThreeCollinear x) (hy : NoThreeCollinear y)
    [NeZero (hullCount x)] [NeZero (hullCount y)]
    {ε : ℝ} (hclose : ∀ i, ‖x i - y i‖ ≤ ε) :
    ∃ σ : Fin (hullCount x) → Fin n,
      ∃ τ : Fin (hullCount y) → Fin n,
        Function.Injective σ ∧ Function.Injective τ ∧
        StrictlyConvexSeq (x ∘ σ) ∧ StrictlyConvexSeq (y ∘ τ) ∧
        |(∑ i : Fin (hullCount x), ‖x (σ (i + 1)) - x (σ i)‖) -
          (∑ i : Fin (hullCount y), ‖y (τ (i + 1)) - y (τ i)‖)| ≤
            2 * ε * Real.pi := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (hullCount x) := ⟨by have hh := three_le_hullCount hn hx; omega⟩
  haveI : NeZero (hullCount y) := ⟨by have hh := three_le_hullCount hn hy; omega⟩
  obtain ⟨σ, hσ, hHullX, _, _, hseqX⟩ :=
    hullChain_internal_edge_supports_configuration x hn hx
  obtain ⟨τ, hτ, hHullY, _, _, hseqY⟩ :=
    hullChain_internal_edge_supports_configuration y hn hy
  let V : Fin (hullCount x) → Point2D := x ∘ σ
  let W : Fin (hullCount y) → Point2D := y ∘ τ
  have hwidthX (θ : ℝ) :
      widthFn V (Real.cos θ) (Real.sin θ) =
        widthFn x (Real.cos θ) (Real.sin θ) := by
    unfold widthFn
    rw [supportFn_eq_of_convexHull_eq (m := n) (V := V) (W := x) hHullX,
      supportFn_eq_of_convexHull_eq (m := n) (V := V) (W := x) hHullX]
  have hwidthY (θ : ℝ) :
      widthFn W (Real.cos θ) (Real.sin θ) =
        widthFn y (Real.cos θ) (Real.sin θ) := by
    unfold widthFn
    rw [supportFn_eq_of_convexHull_eq (m := n) (V := W) (W := y) hHullY,
      supportFn_eq_of_convexHull_eq (m := n) (V := W) (W := y) hHullY]
  have hperimeterX :
      (∑ i : Fin (hullCount x), ‖x (σ (i + 1)) - x (σ i)‖) =
        ∫ θ in (0 : ℝ)..Real.pi, widthFn x (Real.cos θ) (Real.sin θ) := by
    have h := strictlyConvexSeq_perimeter_eq_integral_width
      (three_le_hullCount hn hx) hseqX
    calc
      _ = ∫ θ in (0 : ℝ)..Real.pi, widthFn V (Real.cos θ) (Real.sin θ) := by
        simpa [V, Function.comp_def] using h
      _ = ∫ θ in (0 : ℝ)..Real.pi, widthFn x (Real.cos θ) (Real.sin θ) := by
        rw [intervalIntegral.integral_congr (fun θ _ => hwidthX θ)]
  have hperimeterY :
      (∑ i : Fin (hullCount y), ‖y (τ (i + 1)) - y (τ i)‖) =
        ∫ θ in (0 : ℝ)..Real.pi, widthFn y (Real.cos θ) (Real.sin θ) := by
    have h := strictlyConvexSeq_perimeter_eq_integral_width
      (three_le_hullCount hn hy) hseqY
    calc
      _ = ∫ θ in (0 : ℝ)..Real.pi, widthFn W (Real.cos θ) (Real.sin θ) := by
        simpa [W, Function.comp_def] using h
      _ = ∫ θ in (0 : ℝ)..Real.pi, widthFn y (Real.cos θ) (Real.sin θ) := by
        rw [intervalIntegral.integral_congr (fun θ _ => hwidthY θ)]
  have hbound := integral_width_abs_sub_le_of_pointwise_close hclose
  refine ⟨σ, τ, hσ, hτ, hseqX, hseqY, ?_⟩
  rw [hperimeterX, hperimeterY]
  exact hbound

/-- The hull-chain enumeration, read as a cyclic `RawPolygon`, is strictly
convex and locally convex. The support inequalities handle the cyclic wrap;
general position makes all non-endpoint inequalities strict. -/
theorem exists_strictlyConvexRawPolygon_of_hullChain
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hnoThree : NoThreeCollinear x) :
    ∃ σ : Fin (hullCount x) → Fin n,
      Function.Injective σ ∧
      convexHull ℝ (Set.range (x ∘ σ)) = convexHull ℝ (Set.range x) ∧
      (∀ i : Fin (hullCount x), ∀ hi : i.val + 1 < hullCount x,
        ∀ k : Fin n, 0 ≤ orient (x (σ i))
          (x (σ ⟨i.val + 1, hi⟩)) (x k)) ∧
      (∀ k : Fin n, 0 ≤ orient
        (x (σ ⟨hullCount x - 1, by
          have hh := three_le_hullCount hn hnoThree; omega⟩))
        (x (σ ⟨0, by have hh := three_le_hullCount hn hnoThree; omega⟩)) (x k)) ∧
      let P : RawPolygon := ⟨hullCount x, fun i => x (σ i)⟩
      P.StrictlyConvex ∧ P.LocallyConvex ∧ StrictlyConvexSeq (x ∘ σ) := by
  obtain ⟨σ, hσ, hσhull, hsupport, hclosing, hseq⟩ :=
    hullChain_internal_edge_supports_configuration x hn hnoThree
  let P : RawPolygon := ⟨hullCount x, fun i => x (σ i)⟩
  have hcount : 3 ≤ P.n := by simpa [P] using three_le_hullCount hn hnoThree
  have hnextNe (i : Fin P.n) : i ≠ P.next i := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [P.val_next_eq_ite] at hv
    by_cases hwrap : i.val + 1 = P.n
    · simp [hwrap] at hv
      omega
    · simp [hwrap] at hv
  have hnextNextNe (i : Fin P.n) : P.next (P.next i) ≠ i := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [P.val_next_eq_ite (P.next i), P.val_next_eq_ite i] at hv
    split_ifs at hv <;> omega
  have hprevNeNext (i : Fin P.n) : P.prev i ≠ P.next i := by
    intro heq
    have h := congrArg P.next heq
    rw [P.next_prev] at h
    exact hnextNextNe i h.symm
  have hSC : P.StrictlyConvex := by
    intro i j hji hjnext
    change 0 < orient (x (σ i)) (x (σ (P.next i))) (x (σ j))
    have hge : 0 ≤ orient (x (σ i)) (x (σ (P.next i))) (x (σ j)) := by
      by_cases hnonwrap : i.val + 1 < P.n
      · let k : Fin P.n := ⟨i.val + 1, hnonwrap⟩
        have hnext : P.next i = k := by
          apply Fin.ext
          rw [P.val_next_eq_ite]
          simp [k, show i.val + 1 ≠ P.n by omega]
        rw [hnext]
        exact hsupport i hnonwrap (σ j)
      · have hwrap : i.val + 1 = P.n := by omega
        have hnext : P.next i = ⟨0, by omega⟩ := by
          apply Fin.ext
          rw [P.val_next_eq_ite]
          simp [hwrap]
        have hiLastVal : i.val = P.n - 1 := by
          omega
        have hiLast : i = ⟨P.n - 1, by omega⟩ := Fin.ext hiLastVal
        have hnextLast : P.next ⟨P.n - 1, by omega⟩ = ⟨0, by omega⟩ := by
          simpa [hiLast] using hnext
        simpa [P, hiLast, hnextLast] using hclosing (σ j)
    rcases hge.eq_or_lt with heq | hlt
    · have hij : σ i ≠ σ j := fun he => hji (hσ he).symm
      have hnextj : σ (P.next i) ≠ σ j := fun he => hjnext (hσ he).symm
      have hinext : σ i ≠ σ (P.next i) := fun he => hnextNe i (hσ he)
      exact False.elim (hnoThree (σ i) (σ (P.next i)) (σ j)
        hinext hij hnextj heq.symm)
    · exact hlt
  have hLC : P.LocallyConvex := by
    intro i
    change 0 < orient (P.vertex (P.prev i)) (P.vertex i) (P.vertex (P.next i))
    have hnextNotI : P.next i ≠ P.next (P.prev i) := by
      simpa [P.next_prev] using (hnextNe i).symm
    simpa [P.next_prev] using hSC (P.prev i) (P.next i) (hprevNeNext i).symm hnextNotI
  exact ⟨σ, hσ, hσhull, hsupport, hclosing, hSC, hLC, hseq⟩

/-- The closing side of the strictly convex hull-chain enumeration supports
the full input configuration as well. -/
theorem hullChain_closing_edge_supports_configuration
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hnoThree : NoThreeCollinear x) :
    ∃ σ : Fin (hullCount x) → Fin n,
      Function.Injective σ ∧
      ∀ k : Fin n,
        0 ≤ orient (x (σ ⟨hullCount x - 1,
            by have hh := three_le_hullCount hn hnoThree; omega⟩))
          (x (σ ⟨0, by have hh := three_le_hullCount hn hnoThree; omega⟩)) (x k) := by
  obtain ⟨σ, hσ, _, _, hclosing, _⟩ :=
    hullChain_internal_edge_supports_configuration x hn hnoThree
  exact ⟨σ, hσ, hclosing⟩

/-- A strict midpoint on a supporting line of a full convex-hull realization
forces the two support vertices to be an edge of its simplicial complex. -/
theorem edge_mem_of_supporting_midpoint
    (K : PlanarSimplicialComplex x) {a b : Fin n} (hab : a ≠ b)
    (hnoThree : NoThreeCollinear x)
    (hreal : K.realization = convexHull ℝ (Set.range x))
    (hsupport : ∀ i, 0 ≤ orient (x a) (x b) (x i)) :
    ({a, b} : Finset (Fin n)) ∈ K.edges := by
  classical
  have hinj : Function.Injective x := K.vertices_injective
  have habx : x a ≠ x b := fun heq => hab (hinj heq)
  let p := midpoint ℝ (x a) (x b)
  let f := olerFlipCrossLinear (x b - x a)
  have horient (z : Point2D) : orient (x a) (x b) z = f z - f (x a) := by
    rw [orient_def, ← f.map_sub, olerFlipCrossLinear_apply]
    rfl
  have hpseg : p ∈ segment ℝ (x a) (x b) := by
    exact midpoint_mem_segment (x a) (x b)
  have hpHull : p ∈ convexHull ℝ (Set.range x) := by
    exact segment_subset_convexHull (Set.mem_range_self a) (Set.mem_range_self b) hpseg
  have hpReal : p ∈ K.realization := by rw [hreal]; exact hpHull
  rw [realization] at hpReal
  rcases Set.mem_iUnion.mp hpReal with ⟨s, hs⟩
  rcases Set.mem_iUnion.mp hs with ⟨hsFaces, hps⟩
  have hsupportF : ∀ i, f (x a) ≤ f (x i) := by
    intro i
    have h := hsupport i
    rw [horient] at h
    linarith
  have hpzero : orient (x a) (x b) p = 0 :=
    Segment.orient_eq_zero_of_mem ⟨x a, x b⟩ hpseg
  have hpeq : f p = f (x a) := by
    have h := horient p
    rw [hpzero] at h
    linarith
  let E : Set Point2D := {y | y ∈ x '' (s : Set (Fin n)) ∧ f y = f (x a)}
  have hface : p ∈ convexHull ℝ E := by
    have hbound : ∀ y ∈ x '' (s : Set (Fin n)), (-f) y ≤ -f (x a) := by
      rintro y ⟨i, hi, rfl⟩
      exact neg_le_neg (hsupportF i)
    have hpEq : (-f) p = -f (x a) := by simp [hpeq]
    simpa [E] using
      (mem_convexHull_face (f := -f) (u := -f (x a)) hbound hps hpEq)
  have hEpair : E ⊆ ({x a, x b} : Set Point2D) := by
    intro y hy
    rcases hy with ⟨⟨i, his, rfl⟩, hval⟩
    have hzero : orient (x a) (x b) (x i) = 0 := by
      have h := horient (x i)
      rw [h]
      linarith
    by_cases hia : i = a
    · simp [hia]
    · by_cases hib : i = b
      · simp [hib]
      · exact False.elim (hnoThree a b i hab (Ne.symm hia) (Ne.symm hib) hzero)
  have hstrict := sbtw_midpoint_of_ne (R := ℝ) habx
  have hxaE : x a ∈ E := by
    by_contra hnot
    have hsub : E ⊆ ({x b} : Set Point2D) := by
      intro y hy
      have hpair := hEpair hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair with h | h
      · subst y
        exact False.elim (hnot hy)
      · simp [h]
    have hpSingle := convexHull_mono hsub hface
    rw [convexHull_singleton, Set.mem_singleton_iff] at hpSingle
    exact hstrict.2.2 hpSingle
  have hxbE : x b ∈ E := by
    by_contra hnot
    have hsub : E ⊆ ({x a} : Set Point2D) := by
      intro y hy
      have hpair := hEpair hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair with h | h
      · simp [h]
      · subst y
        exact False.elim (hnot hy)
    have hpSingle := convexHull_mono hsub hface
    rw [convexHull_singleton, Set.mem_singleton_iff] at hpSingle
    exact hstrict.2.1 hpSingle
  have ha : a ∈ s := by
    obtain ⟨i, his, hix⟩ := hxaE.1
    have : i = a := hinj hix
    simpa [this] using his
  have hb : b ∈ s := by
    obtain ⟨i, his, hix⟩ := hxbE.1
    have : i = b := hinj hix
    simpa [this] using his
  have hpair : ({a, b} : Finset (Fin n)) ⊆ s := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  have hcardPair : ({a, b} : Finset (Fin n)).card = 2 := by
    rw [Finset.card_pair hab]
  have hfacePair : ({a, b} : Finset (Fin n)) ∈ K.faces :=
    K.face_closed hsFaces hpair (by simp)
  exact Finset.mem_filter.mpr ⟨hfacePair, hcardPair⟩

/-- Vertex-wise support by a line extends to the full realization when that
realization is the convex hull of the indexed configuration. -/
theorem realization_subset_halfplane_of_vertex_support
    (K : PlanarSimplicialComplex x) {a b : Fin n}
    (hreal : K.realization = convexHull ℝ (Set.range x))
    (hsupport : ∀ i, 0 ≤ orient (x a) (x b) (x i)) :
    K.realization ⊆ {p | 0 ≤ orient (x a) (x b) p} := by
  let f := olerFlipCrossLinear (x b - x a)
  have horient (z : Point2D) : orient (x a) (x b) z = f z - f (x a) := by
    rw [orient_def, ← f.map_sub, olerFlipCrossLinear_apply]
    rfl
  have hvertices : Set.range x ⊆ {p | f (x a) ≤ f p} := by
    rintro p ⟨i, rfl⟩
    have h := hsupport i
    rw [horient] at h
    exact sub_nonneg.mp h
  have hconvex : convexHull ℝ (Set.range x) ⊆ {p | f (x a) ≤ f p} :=
    convexHull_min hvertices (convex_halfSpace_ge f.toLinearMap.isLinear (f (x a)))
  rw [hreal]
  intro p hp
  have h := hconvex hp
  change f (x a) ≤ f p at h
  change 0 ≤ orient (x a) (x b) p
  rw [horient p]
  linarith

/-- If a point of a simplex lies strictly on one side of an edge line, then
some vertex of the simplex lies strictly on that same side. -/
theorem exists_vertex_positive_side_of_mem_simplexHull
    {a b : Point2D} {s : Finset (Fin n)} {p : Point2D}
    (hpos : 0 < orient a b p) (hp : p ∈ simplexHull x s) :
    ∃ i ∈ s, 0 < orient a b (x i) := by
  classical
  let f := olerFlipCrossLinear (b - a)
  have horient (z : Point2D) : orient a b z = f z - f a := by
    rw [orient_def, ← f.map_sub, olerFlipCrossLinear_apply]
    rfl
  by_contra h
  have hvertices : ∀ i ∈ s, f (x i) ≤ f a := by
    intro i hi
    have hnot : ¬ f a < f (x i) := by
      intro hlt
      apply h
      refine ⟨i, hi, ?_⟩
      rw [horient]
      linarith
    exact le_of_not_gt hnot
  have hsubset : x '' (s : Set (Fin n)) ⊆ {z | f z ≤ f a} := by
    rintro z ⟨i, hi, rfl⟩
    exact hvertices i hi
  have hle : f p ≤ f a := by
    have hconv := convexHull_min hsubset
      (convex_halfSpace_le f.toLinearMap.isLinear (f a))
    exact hconv hp
  rw [horient] at hpos
  linarith

/-- Reversing the edge direction turns a strictly negative-side vertex into
the positive-side form above. -/
theorem exists_vertex_negative_side_of_mem_simplexHull
    {a b : Point2D} {s : Finset (Fin n)} {p : Point2D}
    (hneg : orient a b p < 0) (hp : p ∈ simplexHull x s) :
    ∃ i ∈ s, orient a b (x i) < 0 := by
  obtain ⟨i, hi, hpos⟩ := exists_vertex_positive_side_of_mem_simplexHull
    (a := b) (b := a) (by rw [orient_swap₁₂]; linarith) hp
  exact ⟨i, hi, by rw [orient_swap₁₂]; linarith⟩

/-- Every edge whose relative-interior point is interior to the realization
has incident triangles on both sides. The proof chooses nearby points on each
side, uses finiteness to ensure their containing faces also contain the edge
point, then applies the simplicial intersection axiom. -/
theorem exists_incidentTriangles_on_opposite_sides_of_interior_midpoint
    {a b : Fin n} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (hp : ((1 / 2 : ℝ) • (x a + x b)) ∈ interior K.realization) :
    ∃ t u, t ∈ K.incidentTriangles {a, b} ∧ u ∈ K.incidentTriangles {a, b} ∧
      (∃ c ∈ t, 0 < orient (x a) (x b) (x c)) ∧
      (∃ d ∈ u, orient (x a) (x b) (x d) < 0) := by
  classical
  let p : Point2D := (1 / 2 : ℝ) • (x a + x b)
  have hxab : x a ≠ x b := fun h => hab (K.vertices_injective h)
  have hpseg : p ∈ segment ℝ (x a) (x b) := by
    apply (Segment.mem_toSet_iff_exists ⟨x a, x b⟩).2
    refine ⟨1 / 2, by norm_num, ?_⟩
    dsimp [p]
    module
  have hpa : p ≠ x a := by
    intro h
    have hx := congrArg Point2D.x h
    have hy := congrArg Point2D.y h
    simp [p] at hx hy
    exact hxab (Point2D.ext (by linarith) (by linarith))
  have hpb : p ≠ x b := by
    intro h
    have hx := congrArg Point2D.x h
    have hy := congrArg Point2D.y h
    simp [p] at hx hy
    exact hxab (Point2D.ext (by linarith) (by linarith)).symm
  have hline : orient (x a) (x b) p = 0 :=
    Segment.orient_eq_zero_of_mem ⟨x a, x b⟩ hpseg
  have heFaces : ({a, b} : Finset (Fin n)) ∈ K.faces :=
    (Finset.mem_filter.mp he).1
  obtain ⟨r, hr, hreal, havoid⟩ :=
    K.exists_ball_inside_realization_avoiding_faces_not_containing hp
  obtain ⟨qPos, qNeg, hqPosDist, hqNegDist, hqPosSide, hqNegSide⟩ :=
    exists_opposite_orientation_points_in_ball hxab hline hr
  have makeFace (q : Point2D) (hq : q ∈ Metric.ball p r) :
      ∃ s ∈ K.faces, q ∈ simplexHull x s ∧ p ∈ simplexHull x s := by
    have hqReal : q ∈ K.realization := hreal hq
    rcases Set.mem_iUnion.mp hqReal with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs, hqs⟩
    exact ⟨s, hs, hqs, havoid q hq s hs hqs⟩
  have hqPosBall : qPos ∈ Metric.ball p r := by simpa [Metric.mem_ball, dist_comm] using hqPosDist
  have hqNegBall : qNeg ∈ Metric.ball p r := by simpa [Metric.mem_ball, dist_comm] using hqNegDist
  obtain ⟨t, htFaces, hqPosT, hpT⟩ := makeFace qPos hqPosBall
  obtain ⟨u, huFaces, hqNegU, hpU⟩ := makeFace qNeg hqNegBall
  have hsubT := K.edge_subset_face_of_mem_segment hab heFaces hpseg hpa hpb htFaces hpT
  have hsubU := K.edge_subset_face_of_mem_segment hab heFaces hpseg hpa hpb huFaces hpU
  have hpair : simplexHull x ({a, b} : Finset (Fin n)) = segment ℝ (x a) (x b) := by
    simp [simplexHull, Set.image_insert_eq, convexHull_pair]
  have hcardT : t.card = 3 := by
    have htcard := K.face_card_le_three htFaces
    have htwo : 2 ≤ t.card := by
      calc
        2 = ({a, b} : Finset (Fin n)).card := by simp [hab]
        _ ≤ t.card := Finset.card_le_card hsubT
    by_cases heq : t.card = 2
    · have hteq : t = {a, b} := (Finset.eq_of_subset_of_card_le hsubT (by simp [heq, hab])).symm
      have hqSeg : qPos ∈ segment ℝ (x a) (x b) := by
        rw [← hpair, ← hteq]
        exact hqPosT
      have hz := Segment.orient_eq_zero_of_mem ⟨x a, x b⟩ hqSeg
      linarith
    · omega
  have hcardU : u.card = 3 := by
    have hucard := K.face_card_le_three huFaces
    have htwo : 2 ≤ u.card := by
      calc
        2 = ({a, b} : Finset (Fin n)).card := by simp [hab]
        _ ≤ u.card := Finset.card_le_card hsubU
    by_cases heq : u.card = 2
    · have hueq : u = {a, b} := (Finset.eq_of_subset_of_card_le hsubU (by simp [heq, hab])).symm
      have hqSeg : qNeg ∈ segment ℝ (x a) (x b) := by
        rw [← hpair, ← hueq]
        exact hqNegU
      have hz := Segment.orient_eq_zero_of_mem ⟨x a, x b⟩ hqSeg
      linarith
    · omega
  have httri : t ∈ K.triangles := Finset.mem_filter.mpr ⟨htFaces, hcardT⟩
  have hutri : u ∈ K.triangles := Finset.mem_filter.mpr ⟨huFaces, hcardU⟩
  have htinc : t ∈ K.incidentTriangles {a, b} := Finset.mem_filter.mpr ⟨httri, hsubT⟩
  have huinc : u ∈ K.incidentTriangles {a, b} := Finset.mem_filter.mpr ⟨hutri, hsubU⟩
  have hc := exists_vertex_positive_side_of_mem_simplexHull hqPosSide hqPosT
  have hd := exists_vertex_negative_side_of_mem_simplexHull hqNegSide hqNegU
  exact ⟨t, u, htinc, huinc, hc, hd⟩

/-- If the midpoint of an edge lies in the interior of the realization, that
edge is incident to exactly two triangles. The previous lemma supplies
triangles on both sides; a single triangular face cannot contain vertices on
both strict sides while also containing both edge endpoints. -/
theorem incidentTriangles_card_eq_two_of_interior_midpoint
    {a b : Fin n} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (hp : ((1 / 2 : ℝ) • (x a + x b)) ∈ interior K.realization) :
    (K.incidentTriangles {a, b}).card = 2 := by
  obtain ⟨t, u, ht, hu, ⟨c, hc, hcpos⟩, ⟨d, hd, hdneg⟩⟩ :=
    K.exists_incidentTriangles_on_opposite_sides_of_interior_midpoint hab he hp
  have hxab : x a ≠ x b := fun h => hab (K.vertices_injective h)
  have hca : c ≠ a := by
    intro h
    subst c
    simp [orient] at hcpos
  have hcb : c ≠ b := by
    intro h
    subst c
    simp [orient] at hcpos
  have hda : d ≠ a := by
    intro h
    subst d
    simp [orient] at hdneg
  have hdb : d ≠ b := by
    intro h
    subst d
    simp [orient] at hdneg
  have hcd : c ≠ d := by
    intro h
    subst d
    linarith
  have htTri : t ∈ K.triangles := (Finset.mem_filter.mp ht).1
  have huTri : u ∈ K.triangles := (Finset.mem_filter.mp hu).1
  have htFace : t ∈ K.faces := (Finset.mem_filter.mp htTri).1
  have huFace : u ∈ K.faces := (Finset.mem_filter.mp huTri).1
  have hne : t ≠ u := by
    intro h
    have hfour : ({a, b, c, d} : Finset (Fin n)) ⊆ t := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact (Finset.mem_filter.mp ht).2 (by simp)
      · exact (Finset.mem_filter.mp ht).2 (by simp)
      · exact hc
      · rw [h]
        exact hd
    have hcard4 : ({a, b, c, d} : Finset (Fin n)).card = 4 := by
      have hnotbcd : b ∉ ({c, d} : Finset (Fin n)) := by
        simp [hcb.symm, hdb.symm]
      have hcdcard : ({c, d} : Finset (Fin n)).card = 2 := by
        simp [hcd]
      calc
        ({a, b, c, d} : Finset (Fin n)).card = ({b, c, d} : Finset (Fin n)).card + 1 :=
          Finset.card_insert_of_notMem (by simp [hab, hca.symm, hda.symm])
        _ = ({c, d} : Finset (Fin n)).card + 2 := by
          rw [Finset.card_insert_of_notMem hnotbcd]
        _ = 4 := by rw [hcdcard]
    have hbad : 4 ≤ t.card := by
      rw [← hcard4]
      exact Finset.card_le_card hfour
    have hbad' : 4 ≤ u.card := hbad.trans_eq (congrArg Finset.card h)
    have hucard : u.card ≤ 3 := K.face_card_le_three huFace
    omega
  have htcard : t.card ≤ 3 := K.face_card_le_three htFace
  have hpair : ({t, u} : Finset (Finset (Fin n))) ⊆ K.incidentTriangles {a, b} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ht
    · exact hu
  have hle : 2 ≤ (K.incidentTriangles {a, b}).card := by
    calc
      2 = ({t, u} : Finset (Finset (Fin n))).card := by simp [hne]
      _ ≤ _ := Finset.card_le_card hpair
  have hge := K.incidentTriangles_card_le_two (K.card_eq_two_of_mem_edges he)
  omega

/-- A one-triangle edge of a complex realizing a finite convex hull has its
midpoint on the hull boundary. If the midpoint were interior, the two-sided
incidence result would force two incident triangles. -/
theorem midpoint_mem_frontier_of_singleIncidentEdge
    {a b : Fin n} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (hreal : K.realization = convexHull ℝ (Set.range x))
    (hcard : (K.incidentTriangles {a, b}).card = 1) :
    ((1 / 2 : ℝ) • (x a + x b)) ∈ frontier (convexHull ℝ (Set.range x)) := by
  let p : Point2D := (1 / 2 : ℝ) • (x a + x b)
  have hpair : simplexHull x ({a, b} : Finset (Fin n)) = segment ℝ (x a) (x b) := by
    simp [simplexHull, Set.image_insert_eq, convexHull_pair]
  have hpseg : p ∈ segment ℝ (x a) (x b) := by
    apply (Segment.mem_toSet_iff_exists ⟨x a, x b⟩).2
    refine ⟨1 / 2, by norm_num, ?_⟩
    dsimp [p]
    module
  have hfaces : ({a, b} : Finset (Fin n)) ∈ K.faces := (Finset.mem_filter.mp he).1
  have hpHull : p ∈ convexHull ℝ (Set.range x) := by
    rw [← hreal]
    apply Set.mem_iUnion.mpr
    refine ⟨{a, b}, Set.mem_iUnion.mpr ⟨hfaces, ?_⟩⟩
    rw [hpair]
    exact hpseg
  have hpnotInterior : p ∉ interior (convexHull ℝ (Set.range x)) := by
    intro hpInterior
    have htwo := K.incidentTriangles_card_eq_two_of_interior_midpoint hab he (by
      rw [hreal]
      exact hpInterior)
    omega
  have hclosed : IsClosed (convexHull ℝ (Set.range x)) :=
    (Set.finite_range x).isClosed_convexHull ℝ
  rw [frontier, hclosed.closure_eq]
  exact ⟨hpHull, hpnotInterior⟩

/-- A one-triangle edge of a full convex-hull complex has the same endpoints
as one side of a cyclic hull-chain polygon. The midpoint lies on the polygon
boundary; the support half-plane and no-three-collinear condition force both
edge endpoints onto that same hull side. -/
theorem singleIncidentEdge_is_hullSide
    (σ : Fin (hullCount x) → Fin n)
    (hσ : Function.Injective σ)
    (hσhull : convexHull ℝ (Set.range (x ∘ σ)) = convexHull ℝ (Set.range x))
    (hn : 3 ≤ n) (hnoThree : NoThreeCollinear x)
    (hsupport : ∀ i : Fin (hullCount x), ∀ hi : i.val + 1 < hullCount x,
      ∀ k : Fin n, 0 ≤ orient (x (σ i)) (x (σ ⟨i.val + 1, hi⟩)) (x k))
    (hclosing : ∀ k : Fin n, 0 ≤ orient
      (x (σ ⟨hullCount x - 1, by
        have hh := three_le_hullCount hn hnoThree; omega⟩))
      (x (σ ⟨0, by have hh := three_le_hullCount hn hnoThree; omega⟩)) (x k))
    (hSC : (⟨hullCount x, fun i => x (σ i)⟩ : RawPolygon).StrictlyConvex)
    (hLC : (⟨hullCount x, fun i => x (σ i)⟩ : RawPolygon).LocallyConvex)
    {a b : Fin n} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (hreal : K.realization = convexHull ℝ (Set.range x))
    (hcard : (K.incidentTriangles {a, b}).card = 1) :
    ∃ i : Fin (hullCount x),
      ({a, b} : Finset (Fin n)) = {σ i,
        σ ((⟨hullCount x, fun i => x (σ i)⟩ : RawPolygon).next i)} := by
  let P : RawPolygon := ⟨hullCount x, fun i => x (σ i)⟩
  have hcount : 3 ≤ P.n := by simpa [P] using three_le_hullCount hn hnoThree
  let p : Point2D := (1 / 2 : ℝ) • (x a + x b)
  have hpfrontier := K.midpoint_mem_frontier_of_singleIncidentEdge hab he hreal hcard
  have hpfrontier'' : p ∈ frontier (convexHull ℝ (Set.range P.vertex)) := by
    rw [show convexHull ℝ (Set.range P.vertex) = convexHull ℝ (Set.range x) by
      simpa [P, Function.comp_def] using hσhull]
    simpa [p] using hpfrontier
  have hpboundary : P.OnBoundary p :=
    (P.onBoundary_iff_mem_frontier hSC hLC hcount p).2 hpfrontier''
  obtain ⟨i, hpi⟩ := hpboundary
  have hnextNe (i : Fin P.n) : i ≠ P.next i := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [P.val_next_eq_ite] at hv
    by_cases hwrap : i.val + 1 = P.n
    · simp [hwrap] at hv
      omega
    · simp [hwrap] at hv
  have hsideZero : orient (P.vertex i) (P.vertex (P.next i)) p = 0 :=
    Segment.orient_eq_zero_of_mem (P.edge i) hpi
  have hmidForm : p = (1 - (1 / 2 : ℝ)) • x a + (1 / 2 : ℝ) • x b := by
    dsimp [p]
    module
  have hsum : 0 = (1 / 2 : ℝ) * orient (P.vertex i) (P.vertex (P.next i)) (x a) +
      (1 / 2 : ℝ) * orient (P.vertex i) (P.vertex (P.next i)) (x b) := by
    rw [← hsideZero, hmidForm, orient_lineMap]
    norm_num
  have hsupportSide (k : Fin n) : 0 ≤ orient (P.vertex i) (P.vertex (P.next i)) (x k) := by
    by_cases hki : k = σ i
    · subst k
      simp [P]
    by_cases hkn : k = σ (P.next i)
    · subst k
      simp [P]
    change 0 ≤ orient (x (σ i)) (x (σ (P.next i))) (x k)
    by_cases hnonwrap : i.val + 1 < P.n
    · let j : Fin P.n := ⟨i.val + 1, hnonwrap⟩
      have hnext : P.next i = j := by
        apply Fin.ext
        rw [P.val_next_eq_ite]
        simp [j, show i.val + 1 ≠ P.n by omega]
      rw [hnext]
      exact hsupport i hnonwrap k
    · have hwrap : i.val + 1 = P.n := by omega
      have hiLastVal : i.val = P.n - 1 := by omega
      have hiLast : i = ⟨P.n - 1, by omega⟩ := Fin.ext hiLastVal
      have hnextLast : P.next ⟨P.n - 1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [P.val_next_eq_ite]
        have hlast : P.n - 1 + 1 = P.n := by omega
        simp [hlast]
      simpa [P, hiLast, hnextLast] using hclosing k
  have hza : orient (P.vertex i) (P.vertex (P.next i)) (x a) = 0 := by
    have hge := hsupportSide a
    nlinarith [hsum, hsupportSide b]
  have hzb : orient (P.vertex i) (P.vertex (P.next i)) (x b) = 0 := by
    have hge := hsupportSide b
    nlinarith [hsum, hsupportSide a]
  have hsideNe : σ i ≠ σ (P.next i) := by
    intro heq
    apply hnextNe i
    exact hσ heq
  have ha : a = σ i ∨ a = σ (P.next i) := by
    by_contra h
    have h₁ : σ i ≠ a := fun e => h (Or.inl e.symm)
    have h₂ : σ (P.next i) ≠ a := fun e => h (Or.inr e.symm)
    exact hnoThree (σ i) (σ (P.next i)) a hsideNe h₁ h₂ (by simpa [P] using hza)
  have hb : b = σ i ∨ b = σ (P.next i) := by
    by_contra h
    have h₁ : σ i ≠ b := fun e => h (Or.inl e.symm)
    have h₂ : σ (P.next i) ≠ b := fun e => h (Or.inr e.symm)
    exact hnoThree (σ i) (σ (P.next i)) b hsideNe h₁ h₂ (by simpa [P] using hzb)
  have habx : x a ≠ x b := fun heq => hab (K.vertices_injective heq)
  refine ⟨i, ?_⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab (ha.trans hb.symm))
  · simp [ha, hb, Finset.pair_comm, P]
  · simp [ha, hb, Finset.pair_comm, P]
  · exact False.elim (hab (ha.trans hb.symm))

/-- A non-isolated edge on a supporting line of the whole realization has
exactly one incident triangle. Two incident faces would have third vertices
on opposite sides by the shared-edge intersection theorem, while containment
in the supporting half-plane forces both orientations to have the same sign. -/
theorem incidentTriangles_card_eq_one_of_supportingEdge
    {a b : Fin n} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (hnoThree : NoThreeCollinear x)
    (hhalf : K.realization ⊆ {p | 0 ≤ orient (x a) (x b) p})
    (hpositive : 0 < (K.incidentTriangles {a, b}).card) :
    (K.incidentTriangles {a, b}).card = 1 := by
  have hupper := K.incidentTriangles_card_le_two (K.card_eq_two_of_mem_edges he)
  have hnotTwo : (K.incidentTriangles {a, b}).card ≠ 2 := by
    intro htwo
    obtain ⟨a', b', c, d, heq, htriC, htriD, ha'b', ha'c, hb'c,
      ha'd, hb'd, hcd, hproduct⟩ :=
      K.exists_two_incident_face_vertices (K.card_eq_two_of_mem_edges he) htwo
    have hpair : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
      have ha'mem : a' ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
      have hb'mem : b' ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'mem hb'mem
      rcases ha'mem with haA | haB <;> rcases hb'mem with hbA | hbB
      · exact False.elim (ha'b' (haA.trans hbA.symm))
      · exact Or.inl ⟨haA, hbB⟩
      · exact Or.inr ⟨haB, hbA⟩
      · exact False.elim (ha'b' (haB.trans hbB.symm))
    have hca : a ≠ c := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha'c
      · exact hb'c
    have hcb : b ≠ c := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb'c
      · exact ha'c
    have hda : a ≠ d := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha'd
      · exact hb'd
    have hdb : b ≠ d := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb'd
      · exact ha'd
    have hca' := hnoThree a b c hab hca hcb
    have hda' := hnoThree a b d hab hda hdb
    have hcReal : x c ∈ K.realization := by
      rw [realization]
      apply Set.mem_iUnion.mpr
      refine ⟨{a', b', c}, Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp htriC).1, ?_⟩⟩
      exact subset_convexHull ℝ _ ⟨c, by simp, rfl⟩
    have hdReal : x d ∈ K.realization := by
      rw [realization]
      apply Set.mem_iUnion.mpr
      refine ⟨{a', b', d}, Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp htriD).1, ?_⟩⟩
      exact subset_convexHull ℝ _ ⟨d, by simp, rfl⟩
    have hcge : 0 ≤ orient (x a) (x b) (x c) := hhalf hcReal
    have hdge : 0 ≤ orient (x a) (x b) (x d) := hhalf hdReal
    have hcPositive : 0 < orient (x a) (x b) (x c) := by
      rcases hcge.eq_or_lt with heq0 | hgt
      · exact False.elim (hca' heq0.symm)
      · exact hgt
    have hdPositive : 0 < orient (x a) (x b) (x d) := by
      rcases hdge.eq_or_lt with heq0 | hgt
      · exact False.elim (hda' heq0.symm)
      · exact hgt
    have hprodPos : 0 < orient (x a') (x b') (x c) * orient (x a') (x b') (x d) := by
      rcases hpair with ⟨haeq, hbeq⟩ | ⟨haeq, hbeq⟩
      · rw [haeq, hbeq]
        exact mul_pos hcPositive hdPositive
      · have hcNegative : orient (x a') (x b') (x c) < 0 := by
          rw [haeq, hbeq, orient_swap₁₂]
          linarith
        have hdNegative : orient (x a') (x b') (x d) < 0 := by
          rw [haeq, hbeq, orient_swap₁₂]
          linarith
        exact mul_pos_of_neg_of_neg hcNegative hdNegative
    linarith
  omega

/-- Every side of one enumerated convex-hull cycle is an edge incident to
exactly one triangle in a full simplicial triangulation of that hull. -/
theorem hullChain_edges_mem
    (K : PlanarSimplicialComplex x) (hn : 3 ≤ n)
    (hnoThree : NoThreeCollinear x)
    (hreal : K.realization = convexHull ℝ (Set.range x))
    (hpositive : ∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card) :
    ∃ σ : Fin (hullCount x) → Fin n,
      Function.Injective σ ∧
      (∀ i : Fin (hullCount x), ∀ hi : i.val + 1 < hullCount x,
        ({σ i, σ ⟨i.val + 1, hi⟩} : Finset (Fin n)) ∈ K.edges ∧
          (K.incidentTriangles {σ i, σ ⟨i.val + 1, hi⟩}).card = 1) ∧
      (({σ ⟨hullCount x - 1, by have hh := three_le_hullCount hn hnoThree; omega⟩,
        σ ⟨0, by have hh := three_le_hullCount hn hnoThree; omega⟩} : Finset (Fin n)) ∈ K.edges ∧
        (K.incidentTriangles {σ ⟨hullCount x - 1, by have hh := three_le_hullCount hn hnoThree; omega⟩,
          σ ⟨0, by have hh := three_le_hullCount hn hnoThree; omega⟩}).card = 1) ∧
      (∀ e ∈ K.edges, (K.incidentTriangles e).card = 1 →
        ∃ i : Fin (hullCount x), e = {σ i,
          σ ⟨(i.val + 1) % hullCount x,
            Nat.mod_lt _ (by have hh := three_le_hullCount hn hnoThree; omega)⟩}) ∧
      StrictlyConvexSeq (x ∘ σ) := by
  obtain ⟨σ, hσ, hσhull, hsupport, hclosing, hSC, hLC, hseq⟩ :=
    exists_strictlyConvexRawPolygon_of_hullChain x hn hnoThree
  refine ⟨σ, hσ, ?_, ?_, ?_, hseq⟩
  · intro i hi
    let j : Fin (hullCount x) := ⟨i.val + 1, hi⟩
    have hij : i ≠ j := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [j] at hval
    have hσij : σ i ≠ σ j := fun heq => hij (hσ heq)
    have he := edge_mem_of_supporting_midpoint K hσij hnoThree hreal
      (fun k => hsupport i hi k)
    have hhalf := K.realization_subset_halfplane_of_vertex_support hreal
      (fun k => hsupport i hi k)
    have hone := K.incidentTriangles_card_eq_one_of_supportingEdge hσij he hnoThree
      hhalf (hpositive _ he)
    exact ⟨he, hone⟩
  · let last : Fin (hullCount x) := ⟨hullCount x - 1, by
      have hh := three_le_hullCount hn hnoThree
      omega⟩
    let first : Fin (hullCount x) := ⟨0, by
      have hh := three_le_hullCount hn hnoThree
      omega⟩
    have hlastNeFirst : last ≠ first := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [last, first] at hval
      have hh := three_le_hullCount hn hnoThree
      omega
    have hσne : σ last ≠ σ first := fun heq => hlastNeFirst (hσ heq)
    have he := edge_mem_of_supporting_midpoint K hσne hnoThree hreal
      (fun k => hclosing k)
    have hhalf := K.realization_subset_halfplane_of_vertex_support hreal
      (fun k => hclosing k)
    have hone := K.incidentTriangles_card_eq_one_of_supportingEdge hσne he hnoThree
      hhalf (hpositive _ he)
    exact ⟨he, hone⟩
  · intro e he hcard
    have heCard : e.card = 2 := K.card_eq_two_of_mem_edges he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heCard
    obtain ⟨i, hside⟩ := K.singleIncidentEdge_is_hullSide σ hσ hσhull hn hnoThree
      hsupport hclosing hSC hLC hab he hreal hcard
    let P : RawPolygon := ⟨hullCount x, fun i => x (σ i)⟩
    have hP : P.n = hullCount x := rfl
    have hPpos : 0 < hullCount x := by
      have hh := three_le_hullCount hn hnoThree
      omega
    have hi : i.val < hullCount x := i.isLt
    have hnextMod : P.next i = ⟨(i.val + 1) % hullCount x,
        Nat.mod_lt _ hPpos⟩ := by
      apply Fin.ext
      rw [P.val_next_eq_ite]
      by_cases hlt : i.val + 1 < hullCount x
      · simp [Nat.mod_eq_of_lt hlt]
        omega
      · have heq : i.val + 1 = hullCount x := by omega
        have heqP : i.val + 1 = P.n := by simpa [P] using heq
        simp [heqP, hP, Nat.mod_self]
    rw [hnextMod] at hside
    exact ⟨i, hside⟩

/-- Distinct positions on a cyclic polygon with at least three vertices define
distinct unoriented sides. -/
theorem hullChain_side_injective
    (σ : Fin (hullCount x) → Fin n) (hσ : Function.Injective σ)
    (hn : 3 ≤ hullCount x) :
    Function.Injective (fun i : Fin (hullCount x) =>
      ({σ i, σ ((⟨hullCount x, fun j => x (σ j)⟩ : RawPolygon).next i)} : Finset (Fin n))) := by
  let P : RawPolygon := ⟨hullCount x, fun j => x (σ j)⟩
  have hPbound : 3 ≤ P.n := by simpa [P] using hn
  have hnextNe (i : Fin P.n) : i ≠ P.next i := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [P.val_next_eq_ite] at hv
    by_cases hwrap : i.val + 1 = P.n
    · simp [hwrap] at hv
      omega
    · simp [hwrap] at hv
  have hnextNextNe (i : Fin P.n) : P.next (P.next i) ≠ i := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [P.val_next_eq_ite (P.next i), P.val_next_eq_ite i] at hv
    split_ifs at hv <;> omega
  intro i j hij
  have hijPair : ({σ i, σ (P.next i)} : Finset (Fin n)) =
      {σ j, σ (P.next j)} := by simpa [P] using hij
  have hiMem : σ i ∈ ({σ j, σ (P.next j)} : Finset (Fin n)) := by
    rw [← hijPair]
    simp
  have hiCases : i = j ∨ i = P.next j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiMem
    rcases hiMem with h | h
    · exact Or.inl (hσ h)
    · exact Or.inr (hσ h)
  rcases hiCases with rfl | hij'
  · rfl
  · have hnextMem : σ (P.next (P.next j)) ∈
        ({σ j, σ (P.next j)} : Finset (Fin n)) := by
      rw [← hijPair]
      simp [hij']
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnextMem
    rcases hnextMem with h | h
    · exact False.elim (hnextNextNe j (hσ h))
    · have hnextInj := P.next_injective (hσ h)
      exact False.elim (hnextNe j hnextInj.symm)

/-- In a full triangulation of a nondegenerate convex hull, the weighted
complex perimeter is exactly the sum of lengths of the sides of its cyclic
hull-chain polygon. -/
theorem perimeter_eq_hullChain_sideLengthSum
    (K : PlanarSimplicialComplex x) (hn : 3 ≤ n)
    (hnoThree : NoThreeCollinear x)
    (hreal : K.realization = convexHull ℝ (Set.range x))
    (hpositive : ∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card) :
    ∃ σ : Fin (hullCount x) → Fin n, Function.Injective σ ∧
      K.perimeter = ∑ i : Fin (hullCount x),
        edgeLength (x := x) {σ i,
          σ ((⟨hullCount x, fun j => x (σ j)⟩ : RawPolygon).next i)} ∧
      (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card =
        hullCount x ∧ StrictlyConvexSeq (x ∘ σ) := by
  obtain ⟨σ, hσ, hforward, hclosing, hconverse, hseq⟩ :=
    K.hullChain_edges_mem hn hnoThree hreal hpositive
  let P : RawPolygon := ⟨hullCount x, fun j => x (σ j)⟩
  let side : Fin P.n → Finset (Fin n) := fun i => {σ i, σ (P.next i)}
  have hPbound : 3 ≤ P.n := by simpa [P] using three_le_hullCount hn hnoThree
  have hSideInjective : Function.Injective side := by
    simpa [side, P] using hullChain_side_injective σ hσ
      (three_le_hullCount hn hnoThree)
  have hnextMod (i : Fin P.n) : P.next i =
      ⟨(i.val + 1) % P.n, Nat.mod_lt _ (by omega)⟩ := by
    have hi := i.isLt
    apply Fin.ext
    rw [P.val_next_eq_ite]
    by_cases hlt : i.val + 1 < P.n
    · simp [Nat.mod_eq_of_lt hlt]
      omega
    · have heq : i.val + 1 = P.n := by omega
      simp [heq]
  have hsideMem : ∀ i : Fin P.n, side i ∈ K.edges ∧
      (K.incidentTriangles (side i)).card = 1 := by
    intro i
    by_cases hlt : i.val + 1 < P.n
    · let j : Fin P.n := ⟨i.val + 1, hlt⟩
      have hnext : P.next i = j := by
        apply Fin.ext
        rw [P.val_next_eq_ite]
        simp [j, show i.val + 1 ≠ P.n by omega]
      have h := hforward i (by simpa [P] using hlt)
      simpa [side, P, hnext, j] using h
    · have hi := i.isLt
      have hwrap : i.val + 1 = P.n := by omega
      have hiLastVal : i.val = P.n - 1 := by omega
      have hiLast : i = ⟨P.n - 1, by omega⟩ := Fin.ext hiLastVal
      have hnextLast : P.next ⟨P.n - 1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [P.val_next_eq_ite]
        have hlast : P.n - 1 + 1 = P.n := by omega
        simp [hlast]
      have h := hclosing
      simpa [side, P, hiLast, hnextLast] using h
  let boundary : Finset (Finset (Fin n)) :=
    K.edges.filter (fun e => (K.incidentTriangles e).card = 1)
  let sides : Finset (Finset (Fin n)) := Finset.univ.image side
  have hboundary : boundary = sides := by
    classical
    ext e
    simp only [boundary, sides, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hcard⟩
      obtain ⟨i, hside⟩ := hconverse e he hcard
      have hside' : side i = e := by
        change {σ i, σ (P.next i)} = e
        rw [hnextMod i]
        simpa [P] using hside.symm
      exact ⟨i, hside'⟩
    · rintro ⟨i, -, rfl⟩
      exact hsideMem i
  have hperimeter : K.perimeter =
      ∑ e ∈ boundary, edgeLength (x := x) e := by
    classical
    rw [PlanarSimplicialComplex.perimeter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    have hecard := K.card_eq_two_of_mem_edges he
    have hinc := K.incidentTriangles_card_le_two hecard
    have hpos := hpositive e he
    by_cases hone : (K.incidentTriangles e).card = 1
    · simp [hone]
    · have htwo : (K.incidentTriangles e).card = 2 := by omega
      simp [htwo]
  rw [hperimeter, hboundary]
  have hsum := Finset.sum_image (s := (Finset.univ : Finset (Fin P.n)))
    (g := side) (f := fun e => edgeLength (x := x) e)
    (fun i _ j _ hij => hSideInjective hij)
  refine ⟨σ, hσ, ?_, ?_, hseq⟩
  · change (∑ e ∈ Finset.univ.image side, edgeLength (x := x) e) =
      ∑ i : Fin P.n, edgeLength (x := x) (side i)
    simpa [P, side] using hsum
  · have hcardSides : sides.card = hullCount x := by
      change (Finset.univ.image side).card = hullCount x
      rw [Finset.card_image_of_injOn (fun i _ j _ hij => hSideInjective hij)]
      simp [P]
    change boundary.card = hullCount x
    rw [hboundary]
    exact hcardSides

set_option linter.style.haveILetI false in
/-- The weighted boundary perimeter of a full triangulation of a point set
contained in a disk is bounded by the circumference of that disk. -/
theorem perimeter_le_two_pi_mul_radius_of_hull_in_disk
    (K : PlanarSimplicialComplex x) (hn : 3 ≤ n)
    (hnoThree : NoThreeCollinear x)
    (hreal : K.realization = convexHull ℝ (Set.range x))
    (hpositive : ∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card)
    {ρ : ℝ} (hbound : ∀ i, ‖x i‖ ≤ ρ) :
    K.perimeter ≤ 2 * Real.pi * ρ := by
  obtain ⟨σ, hσ, hperim, _, hseq⟩ :=
    K.perimeter_eq_hullChain_sideLengthSum hn hnoThree hreal hpositive
  let P : RawPolygon := ⟨hullCount x, fun i => x (σ i)⟩
  have hPbound : 3 ≤ P.n := by
    simpa [P] using three_le_hullCount hn hnoThree
  haveI : NeZero P.n := ⟨by omega⟩
  have hnextEq (i : Fin P.n) : P.next i = i + 1 := by
    apply Fin.ext
    rw [P.val_next_eq_ite, Fin.val_add]
    by_cases hi : i.val + 1 < P.n
    · simp [Nat.mod_eq_of_lt hi]
      exact Nat.ne_of_lt hi
    · have heq : i.val + 1 = P.n := by omega
      simp [heq]
  have hnextNe (i : Fin P.n) : i ≠ P.next i := by
    rw [hnextEq]
    exact (fin_three_consecutive hPbound i).1
  have hlength :
      (∑ i : Fin P.n, edgeLength (x := x) {σ i, σ (P.next i)}) =
        ∑ i : Fin P.n, ‖x (σ (i + 1)) - x (σ i)‖ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hnextEq]
    have hσne : σ i ≠ σ (i + 1) := by
      intro he
      have he' : σ i = σ (P.next i) := by simpa [hnextEq] using he
      exact hnextNe i (hσ he')
    rw [edgeLength_pair_eq_dist hσne, dist_eq_norm]
    rw [norm_sub_rev]
  have hperim' : K.perimeter =
      ∑ i : Fin P.n, edgeLength (x := x) {σ i, σ (P.next i)} := by
    simpa [P] using hperim
  have hseqBound := strictlyConvexSeq_perimeter_le_two_pi_mul_radius
    hPbound hseq (fun i => hbound (σ i))
  rw [hperim', hlength]
  simpa [Function.comp] using hseqBound

/-- A triangle and an edge on the opposite side of one of its supporting
diagonals meet only at their shared endpoint. The separating linear
functional is the signed distance coordinate induced by the diagonal. -/
theorem convexHull_segment_inter_triangle_eq_endpoint_of_separatingFunctional
    (A B C D : Point2D) (f : Point2D →L[ℝ] ℝ)
    (hD : f D = f B) (hA : f B < f A) (hC : f C < f B) :
    convexHull ℝ ({B, C} : Set Point2D) ∩
      convexHull ℝ ({A, B, D} : Set Point2D) = {B} := by
  let u := f B
  have hA' : u < f A := hA
  have hC' : f C < u := hC
  have hpair : ∀ p ∈ ({B, C} : Set Point2D), f p ≤ u := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact le_rfl
    · exact hC'.le
  have htriangle : ∀ p ∈ ({A, B, D} : Set Point2D), u ≤ f p := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hA'.le
    · exact le_rfl
    · rw [hD]
  have hpairHull : convexHull ℝ ({B, C} : Set Point2D) ⊆ {p | f p ≤ u} :=
    convexHull_min hpair (convex_halfSpace_le f.toLinearMap.isLinear u)
  have htriangleHull : convexHull ℝ ({A, B, D} : Set Point2D) ⊆ {p | u ≤ f p} :=
    convexHull_min htriangle (convex_halfSpace_ge f.toLinearMap.isLinear u)
  apply Set.Subset.antisymm
  · intro p hp
    have hle := hpairHull hp.1
    have hge := htriangleHull hp.2
    have hpeq : f p = u := le_antisymm hle hge
    have hface := mem_convexHull_face hpair hp.1 hpeq
    have hset : {p ∈ ({B, C} : Set Point2D) | f p = u} = {B} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(rfl | rfl), hval⟩
        · simp
        · exact False.elim ((ne_of_lt hC') hval)
      · rintro rfl
        exact ⟨Or.inl rfl, rfl⟩
    rw [hset, convexHull_singleton] at hface
    simpa using hface
  · intro p hp
    have hpB : p = B := by simpa using hp
    subst p
    constructor
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)

/-- A triangle and an edge on opposite sides of a diagonal meet only at
their common endpoint. The sign condition is symmetric: either diagonal
orientation may put the triangle on the positive side. -/
theorem convexHull_segment_inter_triangle_eq_endpoint
    (A B C D : Point2D)
    (hside : orient B D A * orient B D C < 0) :
    convexHull ℝ ({B, C} : Set Point2D) ∩
      convexHull ℝ ({A, B, D} : Set Point2D) = {B} := by
  let g := olerFlipCrossLinear (D - B)
  let u := g B
  have horient (p : Point2D) : orient B D p = g p - u := by
    rw [orient_def, ← g.map_sub, olerFlipCrossLinear_apply]
    rfl
  have hD : g D = u := by
    have h := horient D
    simp [g, u] at h
    linarith
  by_cases hApos : 0 < orient B D A
  · have hCneg : orient B D C < 0 := by nlinarith [hside, hApos]
    have hA' : u < g A := by
      have h := horient A
      rw [h] at hApos
      linarith
    have hC' : g C < u := by
      have h := horient C
      rw [h] at hCneg
      linarith
    exact convexHull_segment_inter_triangle_eq_endpoint_of_separatingFunctional
      A B C D g hD hA' hC'
  · have hAneg : orient B D A < 0 := by
      have hAne : orient B D A ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hside
        norm_num at hside
      exact lt_of_le_of_ne (le_of_not_gt hApos) hAne
    have hCpos : 0 < orient B D C := by nlinarith [hside, hAneg]
    have hA' : -u < -g A := by
      have h := horient A
      rw [h] at hAneg
      linarith
    have hC' : -g C < -u := by
      have h := horient C
      rw [h] at hCpos
      linarith
    have hD' : (-g) D = -u := by change -(g D) = -u; rw [hD]
    exact convexHull_segment_inter_triangle_eq_endpoint_of_separatingFunctional
      A B C D (-g) hD' hA' hC'

/-- Indexed form of the supporting-diagonal intersection lemma for a retained
outer edge and one of the replacement triangles. -/
theorem simplexHull_outerEdge_inter_newTriangle_eq_endpoint
    (a b c d : Fin n)
    (hside : orient (x b) (x d) (x a) * orient (x b) (x d) (x c) < 0) :
    simplexHull x ({b, c} : Finset (Fin n)) ∩
      simplexHull x ({a, b, d} : Finset (Fin n)) = {x b} := by
  have hpair : simplexHull x ({b, c} : Finset (Fin n)) =
      convexHull ℝ ({x b, x c} : Set Point2D) := by
    unfold simplexHull
    congr 1
    ext p
    simp
  have htriangle : simplexHull x ({a, b, d} : Finset (Fin n)) =
      convexHull ℝ ({x a, x b, x d} : Set Point2D) := by
    rw [simplexHull_triple_eq_triangle_toSet]
    rfl
  rw [hpair, htriangle]
  exact convexHull_segment_inter_triangle_eq_endpoint
    (x a) (x b) (x c) (x d) hside

/-- A subface of an outer edge has the expected intersection with a new
triangle whenever the whole edge meets that triangle only at one endpoint. -/
theorem simplexHull_subset_edge_inter_triangle
    (b c : Fin n) (t u : Finset (Fin n))
    (hbc : b ≠ c) (hinj : Function.Injective x)
    (hu : u ⊆ {b, c}) (hbT : b ∈ t)
    (hinter : simplexHull x ({b, c} : Finset (Fin n)) ∩ simplexHull x t = {x b}) :
    simplexHull x u ∩ simplexHull x t = simplexHull x (u ∩ t) := by
  have hB : x b ∈ simplexHull x t := by
    apply subset_convexHull ℝ _
    exact ⟨b, by simpa using hbT, rfl⟩
  have hCpair : x c ∈ simplexHull x ({b, c} : Finset (Fin n)) := by
    apply subset_convexHull ℝ _
    exact ⟨c, by simp, rfl⟩
  have hCnotT : x c ∉ simplexHull x t := by
    intro hC
    have hmem : x c ∈ simplexHull x ({b, c} : Finset (Fin n)) ∩ simplexHull x t :=
      ⟨hCpair, hC⟩
    rw [hinter] at hmem
    have heq : x c = x b := by simpa using hmem
    exact hbc (hinj heq).symm
  have hcT : c ∉ t := by
    intro hc
    exact hCnotT (by
      apply subset_convexHull ℝ _
      exact ⟨c, by simpa using hc, rfl⟩)
  have hmono : simplexHull x u ⊆ simplexHull x ({b, c} : Finset (Fin n)) := by
    unfold simplexHull
    apply convexHull_mono
    rintro p ⟨i, hi, rfl⟩
    exact ⟨i, hu hi, rfl⟩
  by_cases hb : b ∈ u
  · have hfin : u ∩ t = ({b} : Finset (Fin n)) := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hiu, hit⟩
        have hi := hu hiu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hib | hic
        · subst i
          simp
        · subst i
          exact (hcT hit).elim
      · intro hi
        have : i = b := by simpa using hi
        subst i
        exact ⟨hb, hbT⟩
    rw [hfin]
    have hsingleton : simplexHull x ({b} : Finset (Fin n)) = {x b} := by
      simp [simplexHull]
    rw [hsingleton]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hpT⟩
      have hpair : p ∈ simplexHull x ({b, c} : Finset (Fin n)) ∩ simplexHull x t :=
        ⟨hmono hp, hpT⟩
      rw [hinter] at hpair
      exact hpair
    · intro hp
      subst p
      constructor
      · apply subset_convexHull ℝ _
        exact ⟨b, by simp [hb], rfl⟩
      · exact hB
  · have hfin : u ∩ t = ∅ := by
      ext i
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hiu, hit⟩
        have hi := hu hiu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hib | hic
        · subst i
          exact (hb hiu).elim
        · subst i
          exact (hcT hit).elim
      · simp
    rw [hfin]
    have hsingleton : simplexHull x ({c} : Finset (Fin n)) = {x c} := by
      simp [simplexHull]
    have hmonoC : simplexHull x u ⊆ {x c} := by
      rw [← hsingleton]
      unfold simplexHull
      apply convexHull_mono
      rintro p ⟨i, hi, rfl⟩
      have hu' := hu hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with hib | hic
      · subst i
        exact (hb hi).elim
      · subst i
        simp
    ext p
    simp only [Set.mem_inter_iff, simplexHull]
    simp
    intro hp hpT
    have hpc := hmonoC hp
    have hpEq : p = x c := by simpa using hpc
    subst p
    exact hCnotT hpT

/-- If every vertex of a face belongs to a triangle, their convex hulls
intersect in exactly the hull of their common vertices. -/
theorem simplexHull_inter_triangle_of_subset
    (u t : Finset (Fin n)) (hu : u ⊆ t) :
    simplexHull x u ∩ simplexHull x t = simplexHull x (u ∩ t) := by
  have hmono : simplexHull x u ⊆ simplexHull x t := by
    unfold simplexHull
    apply convexHull_mono
    rintro p ⟨i, hi, rfl⟩
    exact ⟨i, hu hi, rfl⟩
  have hfin : u ∩ t = u := Finset.inter_eq_left.mpr hu
  rw [hfin]
  ext p
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hp, _⟩
    exact hp
  · intro hp
    exact ⟨hp, hmono hp⟩

/-- Two subfaces of one affinely independent finite face intersect in the
simplex on their common indexed vertices. -/
theorem simplexHull_inter_subfaces_of_affineIndependent
    (s t big : Finset (Fin n)) (hs : s ⊆ big) (ht : t ⊆ big)
    (hinj : Function.Injective x)
    (hAI : AffineIndependent ℝ (fun i : {i // i ∈ big} => x i.1)) :
    simplexHull x s ∩ simplexHull x t = simplexHull x (s ∩ t) := by
  classical
  let source : Type :=
    {p // p ∈ Finset.image x s ∪ Finset.image x t}
  let target : Type := {i // i ∈ big}
  have hpreimage (p : source) : ∃ i : target, x i.1 = p.1 := by
    rcases Finset.mem_union.mp p.2 with hp | hp
    · obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp hp
      exact ⟨⟨i, hs hi⟩, hpi⟩
    · obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp hp
      exact ⟨⟨i, ht hi⟩, hpi⟩
  let e : source ↪ target := {
    toFun := fun p => Classical.choose (hpreimage p)
    inj' := by
      intro p q hpq
      apply Subtype.ext
      calc
        p.1 = x (Classical.choose (hpreimage p)).1 :=
          (Classical.choose_spec (hpreimage p)).symm
        _ = x (Classical.choose (hpreimage q)).1 :=
          congrArg x (congrArg Subtype.val hpq)
        _ = q.1 := Classical.choose_spec (hpreimage q)
  }
  have hcomp : (fun p : source => x (e p).1) = (fun p => p.1) := by
    funext p
    exact Classical.choose_spec (hpreimage p)
  have hsource : AffineIndependent ℝ (fun p : source => p.1) := by
    rw [← hcomp]
    exact hAI.comp_embedding e
  exact simplexHull_inter_eq_of_affineIndependent_union
    s t hinj hsource

/-- Affine independence of an ordered triple transfers to the indexed
subtype of its three-element face. -/
theorem affineIndependent_finset_triple
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAI : AffineIndependent ℝ ![x a, x b, x c]) :
    AffineIndependent ℝ (fun i : {i // i ∈ ({a, b, c} : Finset (Fin n))} => x i.1) := by
  let f : {i // i ∈ ({a, b, c} : Finset (Fin n))} → Fin 3 :=
    fun i => if i.1 = a then 0 else if i.1 = b then 1 else 2
  let e : {i // i ∈ ({a, b, c} : Finset (Fin n))} ↪ Fin 3 := {
    toFun := f
    inj' := by
      intro i j hij
      change f i = f j at hij
      have hi : i.1 = a ∨ i.1 = b ∨ i.1 = c := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using i.2
      have hj : j.1 = a ∨ j.1 = b ∨ j.1 = c := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using j.2
      apply Subtype.ext
      rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
      all_goals
        first
        | exact hi.trans hj.symm
        | simp [f, hi, hj, hab.symm, hac.symm, hbc.symm] at hij
  }
  have hcomp : (fun i : {i // i ∈ ({a, b, c} : Finset (Fin n))} =>
      ![x a, x b, x c] (e i)) = (fun i => x i.1) := by
    funext i
    change ![x a, x b, x c] (f i) = x i.1
    have hi : i.1 = a ∨ i.1 = b ∨ i.1 = c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using i.2
    rcases hi with hi | hi | hi
    · simp [f, hi]
    · simp [f, hi, hab.symm]
    · simp [f, hi, hac.symm, hbc.symm]
  rw [← hcomp]
  exact hAI.comp_embedding e

/-- A nonzero orientation certifies affine independence of the indexed
three-vertex face. -/
theorem affineIndependent_finset_triple_of_orient
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (horient : orient (x a) (x b) (x c) ≠ 0) :
    AffineIndependent ℝ (fun i : {i // i ∈ ({a, b, c} : Finset (Fin n))} => x i.1) := by
  apply affineIndependent_finset_triple (x := x) a b c hab hac hbc
  exact (orient_ne_zero_iff_affineIndependent (x a) (x b) (x c)).mp horient

/-- Affine independence transfers to any indexed subset of a finite face. -/
theorem affineIndependent_finset_subset
    (s t : Finset (Fin n)) (hst : s ⊆ t)
    (hAI : AffineIndependent ℝ (fun i : {i // i ∈ t} => x i.1)) :
    AffineIndependent ℝ (fun i : {i // i ∈ s} => x i.1) := by
  let e : {i // i ∈ s} ↪ {i // i ∈ t} := {
    toFun := fun i => ⟨i.1, hst i.2⟩
    inj' := by
      intro i j hij
      apply Subtype.ext
      exact congrArg (fun z : {z // z ∈ t} => z.1) hij
  }
  have hcomp : (fun i : {i // i ∈ s} =>
      (fun j : {j // j ∈ t} => x j.1) (e i)) =
      (fun i => x i.1) := by
    funext i
    rfl
  rw [← hcomp]
  exact hAI.comp_embedding e

/-- The nonempty-face closure of a finite family of affinely independent
triangles is a planar simplicial complex when every pair of carrier triangles
intersects in the simplex on their common vertices. -/
def ofTriangleFamily (T : Finset (Finset (Fin n)))
    (hinj : Function.Injective x)
    (hcard : ∀ A ∈ T, A.card = 3)
    (hAI : ∀ A ∈ T, AffineIndependent ℝ (fun i : {i // i ∈ A} => x i.1))
    (hinter : ∀ A ∈ T, ∀ B ∈ T,
      simplexHull x A ∩ simplexHull x B = simplexHull x (A ∩ B)) :
    PlanarSimplicialComplex x where
  faces := T.biUnion fun A => A.powerset.erase ∅
  vertices_injective := hinj
  face_nonempty := by
    intro s hs
    obtain ⟨A, hA, hsA⟩ := Finset.mem_biUnion.mp hs
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hsA).1
  face_card_le_three := by
    intro s hs
    obtain ⟨A, hA, hsA⟩ := Finset.mem_biUnion.mp hs
    have hAc := hcard A hA
    exact le_trans (Finset.card_le_card (Finset.mem_powerset.mp
      (Finset.mem_erase.mp hsA).2)) (by omega)
  face_affineIndependent := by
    intro s hs
    obtain ⟨A, hA, hsA⟩ := Finset.mem_biUnion.mp hs
    exact affineIndependent_finset_subset s A
      (Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2) (hAI A hA)
  face_closed := by
    intro s t hs hts ht
    obtain ⟨A, hA, hsA⟩ := Finset.mem_biUnion.mp hs
    apply Finset.mem_biUnion.mpr
    refine ⟨A, hA, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr ?_⟩⟩
    · intro hte
      exact ht.ne_empty hte
    · exact hts.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2)
  geometric_intersection := by
    intro s t hs ht
    obtain ⟨A, hA, hsA⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨B, hB, htB⟩ := Finset.mem_biUnion.mp ht
    let I := A ∩ B
    let U := s ∩ I
    have hsA' : s ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2
    have htB' : t ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp htB).2
    have hAI_A := hAI A hA
    have hAI_B := hAI B hB
    have hfirst := simplexHull_inter_subfaces_of_affineIndependent
      (x := x) s I A hsA' (by intro i hi; exact (Finset.mem_inter.mp hi).1)
      hinj hAI_A
    have hsecond := simplexHull_inter_subfaces_of_affineIndependent
      (x := x) U t B (by
        intro i hi
        exact (Finset.mem_inter.mp (Finset.mem_inter.mp hi).2).2)
      htB' hinj hAI_B
    have hsets : U ∩ t = s ∩ t := by
      ext i
      simp only [U, I, Finset.mem_inter]
      constructor
      · rintro ⟨⟨his, _, _⟩, hit⟩
        exact ⟨his, hit⟩
      · rintro ⟨his, hit⟩
        exact ⟨⟨his, hsA' his, htB' hit⟩, hit⟩
    ext p
    constructor
    · intro hp
      have hpA : p ∈ simplexHull x A :=
        convexHull_mono (by
          intro q hq
          rcases hq with ⟨i, hi, rfl⟩
          exact ⟨i, hsA' hi, rfl⟩) hp.1
      have hpB : p ∈ simplexHull x B :=
        convexHull_mono (by
          intro q hq
          rcases hq with ⟨i, hi, rfl⟩
          exact ⟨i, htB' hi, rfl⟩) hp.2
      have hpI : p ∈ simplexHull x I := by
        rw [← hinter A hA B hB]
        exact ⟨hpA, hpB⟩
      have hpU : p ∈ simplexHull x U := by
        rw [← hfirst]
        exact ⟨hp.1, hpI⟩
      have hpUt : p ∈ simplexHull x (U ∩ t) := by
        rw [← hsecond]
        exact ⟨hpU, hp.2⟩
      simpa [hsets] using hpUt
    · intro hp
      have hpS : p ∈ simplexHull x s :=
        convexHull_mono (by
          intro q hq
          rcases hq with ⟨i, hi, rfl⟩
          exact ⟨i, Finset.inter_subset_left hi, rfl⟩) hp
      have hpT : p ∈ simplexHull x t :=
        convexHull_mono (by
          intro q hq
          rcases hq with ⟨i, hi, rfl⟩
          exact ⟨i, Finset.inter_subset_right hi, rfl⟩) hp
      exact ⟨hpS, hpT⟩


/-- The triangular faces of a complex generated by a family of three-vertex
carriers are exactly those carriers. -/
theorem triangles_ofTriangleFamily (T : Finset (Finset (Fin n)))
    (hinj : Function.Injective x)
    (hcard : ∀ A ∈ T, A.card = 3)
    (hAI : ∀ A ∈ T, AffineIndependent ℝ (fun i : {i // i ∈ A} => x i.1))
    (hinter : ∀ A ∈ T, ∀ B ∈ T,
      simplexHull x A ∩ simplexHull x B = simplexHull x (A ∩ B)) :
    (ofTriangleFamily T hinj hcard hAI hinter).triangles = T := by
  classical
  ext s
  simp only [triangles, ofTriangleFamily, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨A, hA, hface⟩, hs3⟩
    rcases Finset.mem_erase.mp hface with ⟨_, hsub⟩
    have hAc := hcard A hA
    have hEq : s = A := Finset.eq_of_subset_of_card_le
      (Finset.mem_powerset.mp hsub) (by rw [hs3, hAc])
    simpa [hEq] using hA
  · intro hs
    refine ⟨⟨s, hs, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩⟩,
      hcard s hs⟩
    intro hzero
    have := hcard s hs
    simp [hzero] at this

/-- Double-count edge--triangle incidences in a finite planar simplicial
complex. This turns the sum of edge valences into a sum over triangle boundary
edges. -/
theorem sum_incidentTriangle_card_eq_sum_triangle_edges
    (K : PlanarSimplicialComplex x) :
    (∑ e ∈ K.edges, (K.incidentTriangles e).card) =
      ∑ t ∈ K.triangles, (K.edges.filter (fun e => e ⊆ t)).card := by
  classical
  simp only [incidentTriangles, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Every triangle of a face-closed simplicial complex has exactly three
one-dimensional faces. -/
theorem card_edges_subset_triangle_eq_three
    (K : PlanarSimplicialComplex x) {t : Finset (Fin n)}
    (ht : t ∈ K.triangles) : (K.edges.filter (fun e => e ⊆ t)).card = 3 := by
  classical
  have htface := K.triangle_mem_faces ht
  have htcard := K.card_eq_three_of_mem_triangles ht
  have hsubsets : K.edges.filter (fun e => e ⊆ t) =
      t.powerset.filter (fun e => e.card = 2) := by
    ext e
    simp only [Finset.mem_filter, PlanarSimplicialComplex.edges,
      Finset.mem_powerset]
    constructor
    · rintro ⟨⟨heface, hecard⟩, het⟩
      exact ⟨het, hecard⟩
    · rintro ⟨het, hecard⟩
      have heface : e ∈ K.faces := K.face_closed htface het
        (Finset.card_pos.mp (by rw [hecard]; omega))
      exact ⟨⟨heface, hecard⟩, het⟩
  rw [hsubsets]
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htcard
  rw [← Finset.powersetCard_eq_filter]
  simp [hab, hac, hbc]

/-- Summing the local triangle-incidence counts over all edges gives three
incidences per triangular face. -/
theorem sum_incidentTriangle_card_eq_three_mul_triangles
    (K : PlanarSimplicialComplex x) :
    (∑ e ∈ K.edges, (K.incidentTriangles e).card) = 3 * K.triangles.card := by
  rw [sum_incidentTriangle_card_eq_sum_triangle_edges]
  calc
    (∑ t ∈ K.triangles, (K.edges.filter (fun e => e ⊆ t)).card) =
        ∑ t ∈ K.triangles, 3 := by
      apply Finset.sum_congr rfl
      intro t ht
      exact K.card_edges_subset_triangle_eq_three ht
    _ = 3 * K.triangles.card := by simp [Nat.mul_comm]

/-- When every edge has incidence one or two, twice the edge count is the
incidence total plus the number of edges incident to exactly one triangle. -/
theorem two_mul_edges_card_eq_incidenceSum_add_boundaryCard
    (K : PlanarSimplicialComplex x)
    (hpositive : ∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card) :
    2 * K.edges.card =
      (∑ e ∈ K.edges, (K.incidentTriangles e).card) +
        (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card := by
  classical
  have hpoint : ∀ e ∈ K.edges,
      2 = (K.incidentTriangles e).card +
        (if (K.incidentTriangles e).card = 1 then 1 else 0) := by
    intro e he
    have hinc := K.incidentTriangles_card_le_two (K.card_eq_two_of_mem_edges he)
    have hpos := hpositive e he
    by_cases hone : (K.incidentTriangles e).card = 1
    · simp [hone]
    · have htwo : (K.incidentTriangles e).card = 2 := by omega
      simp [htwo]
  calc
    2 * K.edges.card = ∑ e ∈ K.edges, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ K.edges,
        ((K.incidentTriangles e).card +
          (if (K.incidentTriangles e).card = 1 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e he
      exact hpoint e he
    _ = (∑ e ∈ K.edges, (K.incidentTriangles e).card) +
        (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card := by
      have hfilter :
          (∑ e ∈ K.edges,
            (if (K.incidentTriangles e).card = 1 then 1 else 0)) =
          (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card := by
        calc
          _ = ∑ e ∈ K.edges.filter (fun e => (K.incidentTriangles e).card = 1), 1 := by
            rw [← Finset.sum_filter]
          _ = _ := by simp
      rw [Finset.sum_add_distrib, hfilter]

/-- In a finite face-closed complex where every edge is incident to a triangle,
the edge count is determined by the triangle count and the number of
one-triangle edges. -/
theorem two_mul_edges_card_eq_threeTriangles_add_boundaryCard
    (K : PlanarSimplicialComplex x)
    (hpositive : ∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card) :
    2 * K.edges.card = 3 * K.triangles.card +
      (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card := by
  rw [two_mul_edges_card_eq_incidenceSum_add_boundaryCard K hpositive,
    sum_incidentTriangle_card_eq_three_mul_triangles]

/-- If every edge of a finite planar simplicial complex lies in at least
one triangle, its weighted perimeter is exactly the length sum over edges
incident to one triangle. -/
theorem perimeter_eq_sum_singleIncidentEdges
    (K : PlanarSimplicialComplex x)
    (hpositive : ∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card) :
    K.perimeter =
      ∑ e ∈ K.edges.filter (fun e => (K.incidentTriangles e).card = 1),
        edgeLength (x := x) e := by
  classical
  rw [PlanarSimplicialComplex.perimeter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  have hecard := K.card_eq_two_of_mem_edges he
  have hinc := K.incidentTriangles_card_le_two hecard
  have hpos := hpositive e he
  by_cases hone : (K.incidentTriangles e).card = 1
  · simp [hone]
  · have htwo : (K.incidentTriangles e).card = 2 := by omega
    simp [htwo]

/-- Every edge in the nonempty-face closure of a triangle family is
incident to one of its carrier triangles. -/
theorem incidentTriangles_nonempty_ofTriangleFamily
    (T : Finset (Finset (Fin n)))
    (hinj : Function.Injective x)
    (hcard : ∀ A ∈ T, A.card = 3)
    (hAI : ∀ A ∈ T, AffineIndependent ℝ (fun i : {i // i ∈ A} => x i.1))
    (hinter : ∀ A ∈ T, ∀ B ∈ T,
      simplexHull x A ∩ simplexHull x B = simplexHull x (A ∩ B))
    {e : Finset (Fin n)}
    (he : e ∈ (ofTriangleFamily T hinj hcard hAI hinter).edges) :
    0 < ((ofTriangleFamily T hinj hcard hAI hinter).incidentTriangles e).card := by
  classical
  let K := ofTriangleFamily T hinj hcard hAI hinter
  have heface : e ∈ K.faces := (Finset.mem_filter.mp he).1
  change e ∈ T.biUnion (fun A => A.powerset.erase ∅) at heface
  obtain ⟨A, hA, hAface⟩ := Finset.mem_biUnion.mp heface
  have hsub : e ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hAface).2
  have hAtriangle : A ∈ K.triangles := by
    change A ∈ (ofTriangleFamily T hinj hcard hAI hinter).triangles
    rw [triangles_ofTriangleFamily]
    exact hA
  have hincident : A ∈ K.incidentTriangles e := by
    exact Finset.mem_filter.mpr ⟨hAtriangle, hsub⟩
  exact Finset.card_pos.mpr ⟨A, hincident⟩

/-- The triangle-count and incidence-count identities imply Euler
characteristic one as soon as the one-triangle edges have the hull-vertex
count. This isolates the remaining geometric boundary-edge count. -/
theorem eulerCharacteristic_eq_one_of_triangulation_counts
    (K : PlanarSimplicialComplex x) {n h : ℕ}
    (hvertices : K.vertices.card = n)
    (htriangles : K.triangles.card + h + 2 = 2 * n)
    (hincidence : 2 * K.edges.card =
      3 * K.triangles.card +
        (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card)
    (hboundary : (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card = h) :
    K.eulerCharacteristic = 1 := by
  have htrianglesZ : (K.triangles.card : ℤ) + h + 2 = 2 * n := by
    exact_mod_cast htriangles
  have hincidenceZ : 2 * (K.edges.card : ℤ) =
      3 * (K.triangles.card : ℤ) +
        ((K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card : ℤ) := by
    exact_mod_cast hincidence
  have hboundaryZ :
      ((K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card : ℤ) = h := by
    exact_mod_cast hboundary
  rw [eulerCharacteristic, hvertices]
  omega

/-- Conversely, for a triangulation with the standard triangle and edge
incidence counts, Euler characteristic one forces the one-triangle edge count
to equal the hull-vertex count. This separates the topological Euler step
from the geometric identification of the boundary edges. -/
theorem boundaryEdge_count_eq_of_eulerCharacteristic_eq_one
    (K : PlanarSimplicialComplex x) {n h : ℕ}
    (hvertices : K.vertices.card = n)
    (htriangles : K.triangles.card + h + 2 = 2 * n)
    (hincidence : 2 * K.edges.card =
      3 * K.triangles.card +
        (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card)
    (heuler : K.eulerCharacteristic = 1) :
    (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card = h := by
  have htrianglesZ : (K.triangles.card : ℤ) + h + 2 = 2 * n := by
    exact_mod_cast htriangles
  have hincidenceZ : 2 * (K.edges.card : ℤ) =
      3 * (K.triangles.card : ℤ) +
        ((K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card : ℤ) := by
    exact_mod_cast hincidence
  have heulerZ : (K.vertices.card : ℤ) - (K.edges.card : ℤ) +
      (K.triangles.card : ℤ) = 1 := by
    simpa only [eulerCharacteristic] using heuler
  have hverticesZ : (K.vertices.card : ℤ) = n := by exact_mod_cast hvertices
  have hboundaryZ :
      ((K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card : ℤ) = h := by
    omega
  exact_mod_cast hboundaryZ

/-- A triangle-family complex has perimeter equal to the length sum of its
edges incident to exactly one carrier triangle. -/
theorem perimeter_ofTriangleFamily_eq_boundaryEdgeSum
    (T : Finset (Finset (Fin n)))
    (hinj : Function.Injective x)
    (hcard : ∀ A ∈ T, A.card = 3)
    (hAI : ∀ A ∈ T, AffineIndependent ℝ (fun i : {i // i ∈ A} => x i.1))
    (hinter : ∀ A ∈ T, ∀ B ∈ T,
      simplexHull x A ∩ simplexHull x B = simplexHull x (A ∩ B)) :
    (ofTriangleFamily T hinj hcard hAI hinter).perimeter =
      ∑ e ∈ (ofTriangleFamily T hinj hcard hAI hinter).edges.filter
        (fun e => ((ofTriangleFamily T hinj hcard hAI hinter).incidentTriangles e).card = 1),
        edgeLength (x := x) e := by
  apply perimeter_eq_sum_singleIncidentEdges
  intro e he
  exact incidentTriangles_nonempty_ofTriangleFamily T hinj hcard hAI hinter he

/-- The area sum of a complex generated by triangle carriers is the sum over
those carriers, before any geometric area-additivity argument is applied. -/
theorem area_ofTriangleFamily (T : Finset (Finset (Fin n)))
    (hinj : Function.Injective x)
    (hcard : ∀ A ∈ T, A.card = 3)
    (hAI : ∀ A ∈ T, AffineIndependent ℝ (fun i : {i // i ∈ A} => x i.1))
    (hinter : ∀ A ∈ T, ∀ B ∈ T,
      simplexHull x A ∩ simplexHull x B = simplexHull x (A ∩ B)) :
    (ofTriangleFamily T hinj hcard hAI hinter).area =
      ∑ A ∈ T, volume (simplexHull x A) := by
  simp [PlanarSimplicialComplex.area, triangles_ofTriangleFamily]


/-- A general-position triangulation supplies a face-to-face simplicial
complex whose vertex indices are the whole input and whose realization is
the convex hull. This reuses the existing triangulation instead of rebuilding
its combinatorics. -/
theorem exists_planarComplex_of_generalPositionTriangulation
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ∃ K : PlanarSimplicialComplex x,
      K.vertexIndices = Finset.univ ∧
      K.realization = convexHull ℝ (Set.range x) ∧
      K.area = volume (convexHull ℝ (Set.range x)) ∧
      K.perimeter =
        ∑ e ∈ K.edges.filter (fun e => (K.incidentTriangles e).card = 1),
          edgeLength (x := x) e ∧
      (∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card) ∧
      K.triangles.card + hullCount x + 2 = 2 * n ∧
      2 * K.edges.card = 3 * K.triangles.card +
        (K.edges.filter (fun e => (K.incidentTriangles e).card = 1)).card := by
  classical
  obtain ⟨G, hGcard, hccw, hcover, hdisjoint, hunion, harea, _⟩ :=
    exists_triangulation_full x hn hx
  have hverts_inj : Set.InjOn verts (G : Set (Fin n × Fin n × Fin n)) := by
    intro t ht u hu huv
    by_contra htu
    have hsets : (triOf x t).toSet = (triOf x u).toSet := by
      rw [triOf_toSet_eq, triOf_toSet_eq, huv]
    obtain ⟨p, hp⟩ := exists_mem_interior_of_ccw (hccw t ht)
    have hpu : p ∈ interior (triOf x u).toSet := by
      rw [← hsets]
      exact hp
    exact Set.disjoint_left.mp (hdisjoint ht hu htu) hp hpu
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    exact distinct_of_noThree hx hn hne hij
  let T : Finset (Finset (Fin n)) := G.image verts
  have hcardT : ∀ A ∈ T, A.card = 3 := by
    intro A hA
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hA
    have hab : t.1 ≠ t.2.1 := by
      intro h
      have hp := hccw t ht
      rw [h] at hp
      simp [orient] at hp
    have hac : t.1 ≠ t.2.2 := by
      intro h
      have hp := hccw t ht
      rw [h] at hp
      simp [orient] at hp
    have hbc : t.2.1 ≠ t.2.2 := by
      intro h
      have hp := hccw t ht
      rw [h] at hp
      simp [orient] at hp
    simp [verts, hab, hac, hbc]
  have hAIT : ∀ A ∈ T,
      AffineIndependent ℝ (fun i : {i // i ∈ A} => x i.1) := by
    intro A hA
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hA
    have hab : t.1 ≠ t.2.1 := by
      intro h
      have hp := hccw t ht
      rw [h] at hp
      simp [orient] at hp
    have hac : t.1 ≠ t.2.2 := by
      intro h
      have hp := hccw t ht
      rw [h] at hp
      simp [orient] at hp
    have hbc : t.2.1 ≠ t.2.2 := by
      intro h
      have hp := hccw t ht
      rw [h] at hp
      simp [orient] at hp
    exact affineIndependent_finset_triple_of_orient t.1 t.2.1 t.2.2
      hab hac hbc (ne_of_gt (hccw t ht))
  have hinterT : ∀ A ∈ T, ∀ B ∈ T,
      simplexHull x A ∩ simplexHull x B = simplexHull x (A ∩ B) := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst B
      ext p
      simp
    · obtain ⟨t, ht, hAt⟩ := Finset.mem_image.mp hA
      obtain ⟨u, hu, hBu⟩ := Finset.mem_image.mp hB
      have htu : t ≠ u := by
        intro h
        apply hAB
        rw [← hAt, ← hBu, h]
      have hgeom := inter_eq_convexHull_shared hn hx
        (hccw t ht) (hccw u hu) (hdisjoint ht hu htu)
      rw [← hAt, ← hBu]
      simpa [simplexHull, triOf_toSet_eq] using hgeom
  let K := PlanarSimplicialComplex.ofTriangleFamily T hinj hcardT hAIT hinterT
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨t, ht, hit⟩ := hcover i
      have hface : verts t ∈ K.faces := by
        change verts t ∈ (G.image verts).biUnion fun A => A.powerset.erase ∅
        have hne : verts t ≠ ∅ := by
          intro h
          have hcard := hcardT (verts t) (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
          rw [h] at hcard
          simp at hcard
        apply Finset.mem_biUnion.mpr
        exact ⟨verts t, Finset.mem_image.mpr ⟨t, ht, rfl⟩,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩⟩
      exact K.mem_vertexIndices_of_mem_face hface hit
  · ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨s, hs⟩
      rcases Set.mem_iUnion.mp hs with ⟨hsK, hps⟩
      rcases (by simpa [K, PlanarSimplicialComplex.ofTriangleFamily] using hsK) with
        ⟨A, hA, hsA⟩
      have hpA : p ∈ simplexHull x A := by
        change p ∈ convexHull ℝ (x '' (s : Set (Fin n))) at hps
        change p ∈ convexHull ℝ (x '' (A : Set (Fin n)))
        exact (convexHull_mono (by
          intro q hq
          rcases hq with ⟨i, hi, rfl⟩
          exact ⟨i, hsA.2 hi, rfl⟩)) hps
      change p ∈ convexHull ℝ (Set.range x)
      exact convexHull_mono (by
        intro q hq
        rcases hq with ⟨i, hi, rfl⟩
        exact ⟨i, rfl⟩) hpA
    · intro hp
      rw [← hunion] at hp
      rcases Set.mem_iUnion.mp hp with ⟨t, ht⟩
      rcases Set.mem_iUnion.mp ht with ⟨htG, hpT⟩
      have hface : verts t ∈ K.faces := by
        change verts t ∈ (G.image verts).biUnion fun A => A.powerset.erase ∅
        have hne : verts t ≠ ∅ := by
          intro h
          have hcard := hcardT (verts t) (Finset.mem_image.mpr ⟨t, htG, rfl⟩)
          rw [h] at hcard
          simp at hcard
        apply Finset.mem_biUnion.mpr
        exact ⟨verts t, Finset.mem_image.mpr ⟨t, htG, rfl⟩,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩⟩
      have hpA : p ∈ simplexHull x (verts t) := by
        simpa [simplexHull, triOf_toSet_eq] using hpT
      exact Set.mem_iUnion.mpr ⟨verts t, Set.mem_iUnion.mpr ⟨hface, hpA⟩⟩
  · rw [PlanarSimplicialComplex.area_ofTriangleFamily]
    calc
      (∑ A ∈ T, volume (simplexHull x A)) =
          ∑ t ∈ G, volume (simplexHull x (verts t)) := by
        simpa [T] using (Finset.sum_image (s := G) (g := verts)
          (f := fun A => volume (simplexHull x A)) hverts_inj)
      _ = ∑ t ∈ G, volume (triOf x t).toSet := by
        congr 1
        ext t
        simp [simplexHull, triOf_toSet_eq]
      _ = volume (convexHull ℝ (Set.range x)) := harea
  · simpa [K] using perimeter_ofTriangleFamily_eq_boundaryEdgeSum
      T hinj hcardT hAIT hinterT
  · intro e he
    exact incidentTriangles_nonempty_ofTriangleFamily T hinj hcardT hAIT hinterT he
  · have htriangles : K.triangles.card = G.card := by
      rw [PlanarSimplicialComplex.triangles_ofTriangleFamily]
      exact Finset.card_image_of_injOn hverts_inj
    rw [htriangles]
    exact hGcard
  · have hpositive : ∀ e ∈ K.edges, 0 < (K.incidentTriangles e).card := by
      intro e he
      exact incidentTriangles_nonempty_ofTriangleFamily T hinj hcardT hAIT hinterT he
    exact K.two_mul_edges_card_eq_threeTriangles_add_boundaryCard hpositive

/-- The singleton faces are in bijection with the indexed vertices of a
finite planar simplicial complex. -/
private theorem vertices_eq_vertexIndices_singleton_image
    (K : PlanarSimplicialComplex x) :
    K.vertices = K.vertexIndices.image (fun i => ({i} : Finset (Fin n))) := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (K.card_eq_one_of_mem_vertices hs)
    refine Finset.mem_image.mpr ⟨i, ?_, hi.symm⟩
    have his : i ∈ s := by rw [hi]; simp
    exact K.mem_vertexIndices_of_mem_face (K.vertex_mem_faces hs) his
  · intro hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp hs
    have hi' : i ∈ K.vertexIndices := hi
    rcases Finset.mem_biUnion.mp (show i ∈ K.vertexIndices from hi') with
      ⟨t, ht, hit⟩
    have hsub : ({i} : Finset (Fin n)) ⊆ t := by
      intro j hj
      have hji : j = i := by simpa using hj
      simpa [hji] using hit
    have hface : ({i} : Finset (Fin n)) ∈ K.faces :=
      K.face_closed ht hsub (by simp)
    rw [← hsi]
    exact Finset.mem_filter.mpr ⟨hface, by simp⟩

/-- The number of zero-dimensional faces is the number of indexed vertices. -/
private theorem card_vertices_eq_vertexIndices_card
    (K : PlanarSimplicialComplex x) : K.vertices.card = K.vertexIndices.card := by
  classical
  rw [vertices_eq_vertexIndices_singleton_image]
  exact Finset.card_image_of_injective _ (by
    intro i j hij
    simpa using hij)

/-- The existing general-position triangulation of a finite point set has
Euler characteristic one, and its weighted perimeter is the cyclic hull-side
length sum. This packages the boundary-edge classification with the standard
triangulation counts. -/
theorem exists_generalPosition_hullComplex_boundaryData
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x) :
    ∃ K : PlanarSimplicialComplex x,
      K.vertexIndices = Finset.univ ∧
      K.realization = convexHull ℝ (Set.range x) ∧
      K.area = volume (convexHull ℝ (Set.range x)) ∧
      ∃ σ : Fin (hullCount x) → Fin n,
        Function.Injective σ ∧
        K.perimeter = ∑ i : Fin (hullCount x),
          edgeLength (x := x) {σ i,
            σ ((⟨hullCount x, fun j => x (σ j)⟩ : RawPolygon).next i)} ∧
        K.eulerCharacteristic = 1 := by
  obtain ⟨K, hvertices, hrealization, harea, _, hpositive, htriangles, hincidence⟩ :=
    exists_planarComplex_of_generalPositionTriangulation x hn hx
  have hvertexCard : K.vertices.card = n := by
    rw [card_vertices_eq_vertexIndices_card, hvertices]
    simp
  obtain ⟨σ, hσ, hperimeter, hboundary, _⟩ :=
    K.perimeter_eq_hullChain_sideLengthSum hn hx hrealization hpositive
  have heuler := K.eulerCharacteristic_eq_one_of_triangulation_counts
    hvertexCard htriangles hincidence hboundary
  exact ⟨K, hvertices, hrealization, harea, σ, hσ, hperimeter, heuler⟩

/-- Strict convexity of the flip quadrilateral supplies affine independence
for both replacement triangle faces. -/
theorem newFlipTriangles_affineIndependent
    (a b c d : Fin n)
    (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    AffineIndependent ℝ (fun i : {i // i ∈ ({a, c, d} : Finset (Fin n))} => x i.1) ∧
    AffineIndependent ℝ (fun i : {i // i ∈ ({b, c, d} : Finset (Fin n))} => x i.1) := by
  have hno3 := olerQuadrilateralRing_noThreeCollinear a b c d hSC
  have hACD : orient (x a) (x c) (x d) ≠ 0 :=
    hno3 a c d (by simp) (by simp) (by simp) hac had hcd
  have hBCD : orient (x b) (x c) (x d) ≠ 0 :=
    hno3 b c d (by simp) (by simp) (by simp) hbc hbd hcd
  exact ⟨affineIndependent_finset_triple_of_orient a c d hac had hcd hACD,
    affineIndependent_finset_triple_of_orient b c d hbc hbd hcd hBCD⟩

/-- The replacement diagonal is affinely independent as an indexed edge,
by restricting either replacement triangle's affine independence. -/
theorem newFlipDiagonal_affineIndependent
    (a b c d : Fin n)
    (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    AffineIndependent ℝ (fun i : {i // i ∈ ({c, d} : Finset (Fin n))} => x i.1) := by
  have hAI := (newFlipTriangles_affineIndependent (x := x) a b c d
    hac had hbc hbd hcd hSC).1
  exact affineIndependent_finset_subset (x := x) {c, d} {a, c, d}
    (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢; tauto)
    hAI

/-- A segment point lying on a different line through one endpoint must be
that endpoint. This elementary fact handles the outer sides at the boundary
of the first replacement triangle. -/
theorem segment_mem_line_eq_endpoint
    (p q u v z : Point2D)
    (hq : orient u v q = 0) (hp : orient u v p ≠ 0)
    (hz : z ∈ segment ℝ p q) (hline : orient u v z = 0) : z = q := by
  obtain ⟨t, ht, hparam⟩ := (Segment.mem_toSet_iff_exists (s := ⟨p, q⟩)).mp hz
  have hinterp := orient_lineMap u v p q t
  rw [← hparam] at hline
  rw [hinterp, hq, mul_zero, add_zero] at hline
  have htone : t = 1 := by
    rcases mul_eq_zero.mp hline with hzero | hzero
    · linarith
    · exact (hp hzero).elim
  rw [htone] at hparam
  simpa using hparam.symm

/-- The two triangles introduced by a strictly convex quadrilateral meet
exactly in their new common diagonal. The diagonal is a supporting edge for
each triangle, with the opposite vertices on strict opposite sides. -/
theorem newFlipTriangles_inter_eq_diagonal
    (a b c d : Fin n)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    simplexHull x ({a, c, d} : Finset (Fin n)) ∩
        simplexHull x ({b, c, d} : Finset (Fin n)) =
      simplexHull x ({c, d} : Finset (Fin n)) := by
  obtain ⟨hABC, _, hBCD, hBDA⟩ := hSC.quadrilateral_diagonal_orientations
  let T1 : Triangle := ⟨x a, x c, x d⟩
  let T1ccw : Triangle := T1.reverse
  let T2 : Triangle := ⟨x b, x c, x d⟩
  have hT1 : simplexHull x ({a, c, d} : Finset (Fin n)) = T1.toSet := by
    rw [simplexHull_triple_eq_triangle_toSet]
  have hT2 : simplexHull x ({b, c, d} : Finset (Fin n)) = T2.toSet := by
    rw [simplexHull_triple_eq_triangle_toSet]
  have hT1rev : T1ccw.toSet = T1.toSet := by
    unfold T1ccw T1 Triangle.toSet Triangle.reverse
    congr 1
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hT1ccw : T1ccw.IsCCW := by
    change 0 < orient (x a) (x d) (x c)
    have h := hBDA
    simpa [orient_rotate] using h
  have hT2ccw : T2.IsCCW := by
    change 0 < orient (x b) (x c) (x d)
    simpa [orient_rotate] using hBCD
  have hADline : orient (x d) (x c) (x a) ≠ 0 := by
    have h := hBDA
    exact ne_of_gt h
  have hpair : simplexHull x ({c, d} : Finset (Fin n)) =
      segment ℝ (x c) (x d) := by
    unfold simplexHull
    have himage : x '' (({c, d} : Finset (Fin n)) : Set (Fin n)) =
        ({x c, x d} : Set Point2D) := by
      ext p
      simp
    rw [himage, convexHull_pair]
  have hsegment : segment ℝ (x c) (x d) ⊆
      simplexHull x ({c, d} : Finset (Fin n)) := by
    rw [← hpair]
  apply Set.Subset.antisymm
  · intro p hp
    rw [hT1, hT2] at hp
    rcases hp with ⟨hp1, hp2⟩
    have htest1 := (Triangle.mem_toSet_iff_containsTest hT1ccw p).mp (hT1rev ▸ hp1)
    have htest2 := (Triangle.mem_toSet_iff_containsTest hT2ccw p).mp hp2
    have hlineLo : 0 ≤ orient (x d) (x c) p := htest1.2.1
    have hlineHi : 0 ≤ orient (x c) (x d) p := htest2.2.1
    have hline : orient (x d) (x c) p = 0 := by
      rw [orient_swap₁₂] at hlineHi
      linarith
    have hfront : p ∈ frontier T1ccw.toSet := by
      apply (Triangle.mem_frontier_toSet_iff hT1ccw p).2
      exact ⟨htest1, Or.inr (Or.inl hline)⟩
    rcases (Triangle.mem_frontier_toSet_iff_edges hT1ccw p).mp hfront with hAB | hBD | hDA
    · have hpEq := segment_mem_line_eq_endpoint
        (x a) (x d) (x d) (x c) p (by simp) hADline hAB hline
      subst p
      exact hsegment (right_mem_segment ℝ (x c) (x d))
    · change p ∈ segment ℝ (x d) (x c) at hBD
      have hBD' : p ∈ segment ℝ (x c) (x d) := by
        simpa [segment_symm] using hBD
      exact hsegment hBD'
    · change p ∈ segment ℝ (x c) (x a) at hDA
      have hDA' : p ∈ segment ℝ (x a) (x c) := by
        simpa [segment_symm] using hDA
      have hpEq := segment_mem_line_eq_endpoint
        (x a) (x c) (x d) (x c) p (by simp) hADline hDA' hline
      subst p
      exact hsegment (left_mem_segment ℝ (x c) (x d))
  · intro p hp
    have hp' : p ∈ segment ℝ (x c) (x d) := by
      rw [hpair] at hp
      exact hp
    constructor
    · rw [hT1, ← hT1rev]
      exact (convex_convexHull ℝ {x a, x d, x c}).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp'
    · rw [hT2]
      exact (convex_convexHull ℝ {x b, x c, x d}).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp'

/-- Subfaces on opposite sides of a strictly convex flip meet in the hull
of their common vertices, using the shared new diagonal as an intermediate
face. -/
theorem simplexHull_inter_subfaces_of_flipTriangles
    (a b c d : Fin n) (s t : Finset (Fin n))
    (hs : s ⊆ {a, c, d}) (ht : t ⊆ {b, c, d})
    (hinj : Function.Injective x)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    simplexHull x s ∩ simplexHull x t = simplexHull x (s ∩ t) := by
  have hno3 := olerQuadrilateralRing_noThreeCollinear a b c d hSC
  have hACD : AffineIndependent ℝ
      (fun i : {i // i ∈ ({a, c, d} : Finset (Fin n))} => x i.1) :=
    affineIndependent_finset_triple_of_orient a c d hac had hcd
      (hno3 a c d (by simp) (by simp) (by simp) hac had hcd)
  have hBCD : AffineIndependent ℝ
      (fun i : {i // i ∈ ({b, c, d} : Finset (Fin n))} => x i.1) :=
    affineIndependent_finset_triple_of_orient b c d hbc hbd hcd
      (hno3 b c d (by simp) (by simp) (by simp) hbc hbd hcd)
  have hDsubA : ({c, d} : Finset (Fin n)) ⊆ {a, c, d} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with hi | hi
    · simp [hi]
    · simp [hi]
  have hDsubB : ({c, d} : Finset (Fin n)) ⊆ {b, c, d} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with hi | hi
    · simp [hi]
    · simp [hi]
  have hAID := affineIndependent_finset_subset (x := x)
    {c, d} {a, c, d} hDsubA hACD
  have hSdiag := simplexHull_inter_subfaces_of_affineIndependent
    (x := x) s {c, d} {a, c, d} hs hDsubA hinj hACD
  have hTdiag := simplexHull_inter_subfaces_of_affineIndependent
    (x := x) t {c, d} {b, c, d} ht hDsubB hinj hBCD
  have hdiag := newFlipTriangles_inter_eq_diagonal (x := x) a b c d hSC
  have hreduce : simplexHull x s ∩ simplexHull x t =
      (simplexHull x s ∩ simplexHull x {c, d}) ∩
        (simplexHull x t ∩ simplexHull x {c, d}) := by
    ext p
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hps, hpt⟩
      have hpa : p ∈ simplexHull x ({a, c, d} : Finset (Fin n)) := by
        unfold simplexHull at hps ⊢
        exact convexHull_mono (by
          rintro q ⟨i, hi, rfl⟩
          exact ⟨i, hs hi, rfl⟩) hps
      have hpb : p ∈ simplexHull x ({b, c, d} : Finset (Fin n)) := by
        unfold simplexHull at hpt ⊢
        exact convexHull_mono (by
          rintro q ⟨i, hi, rfl⟩
          exact ⟨i, ht hi, rfl⟩) hpt
      have hpD : p ∈ simplexHull x {c, d} := by
        rw [← hdiag]
        exact ⟨hpa, hpb⟩
      exact ⟨⟨hps, hpD⟩, ⟨hpt, hpD⟩⟩
    · rintro ⟨⟨hps, _⟩, ⟨hpt, _⟩⟩
      exact ⟨hps, hpt⟩
  have hfin : (s ∩ ({c, d} : Finset (Fin n))) ∩
      (t ∩ {c, d}) = s ∩ t := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · intro hi
      rcases hi with ⟨his, hit⟩
      have his' := hs his
      have hit' := ht hit
      simp only [Finset.mem_insert, Finset.mem_singleton] at his' hit'
      rcases his' with hia | hic | hid <;>
        rcases hit' with hib | hic' | hid'
      all_goals simp_all
  rw [hreduce, hSdiag, hTdiag]
  have hsub₁ : s ∩ {c, d} ⊆ {c, d} := Finset.inter_subset_right
  have hsub₂ : t ∩ {c, d} ⊆ {c, d} := Finset.inter_subset_right
  rw [simplexHull_inter_subfaces_of_affineIndependent
    (x := x) (s ∩ {c, d}) (t ∩ {c, d}) {c, d} hsub₁ hsub₂ hinj hAID]
  rw [hfin]

/-- For a strictly convex flip quadrilateral, each outer side omitted from a
new triangle meets that triangle exactly at the shared endpoint. The four
cases are stated together so the flip constructor can discharge every new
edge/triangle intersection from this local certificate. -/
theorem newFlipTriangle_outerSide_intersections
    (a b c d : Fin n)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    simplexHull x ({b, d} : Finset (Fin n)) ∩
        simplexHull x ({a, c, d} : Finset (Fin n)) = {x d} ∧
    simplexHull x ({b, c} : Finset (Fin n)) ∩
        simplexHull x ({a, c, d} : Finset (Fin n)) = {x c} ∧
    simplexHull x ({a, c} : Finset (Fin n)) ∩
        simplexHull x ({b, c, d} : Finset (Fin n)) = {x c} ∧
    simplexHull x ({a, d} : Finset (Fin n)) ∩
        simplexHull x ({b, c, d} : Finset (Fin n)) = {x d} := by
  obtain ⟨_, _, hBCD, hBDA⟩ := hSC.quadrilateral_diagonal_orientations
  have hdcB : orient (x d) (x c) (x b) < 0 := by
    rw [orient_swap₂₃]
    linarith
  have hcdA : orient (x c) (x d) (x a) < 0 := by
    rw [orient_swap₁₂]
    linarith
  have hcdB : 0 < orient (x c) (x d) (x b) := by
    simpa [orient_rotate] using hBCD
  have hdcA : 0 < orient (x d) (x c) (x a) := hBDA
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Finset.pair_comm, Finset.insert_comm] using simplexHull_outerEdge_inter_newTriangle_eq_endpoint
      (x := x) a d b c (mul_neg_of_pos_of_neg hdcA hdcB)
  · simpa [Finset.pair_comm, Finset.insert_comm] using simplexHull_outerEdge_inter_newTriangle_eq_endpoint
      (x := x) a c b d (mul_neg_of_neg_of_pos hcdA hcdB)
  · simpa [Finset.pair_comm, Finset.insert_comm] using simplexHull_outerEdge_inter_newTriangle_eq_endpoint
      (x := x) b c a d (mul_neg_of_pos_of_neg hcdB hcdA)
  · simpa [Finset.pair_comm, Finset.insert_comm] using simplexHull_outerEdge_inter_newTriangle_eq_endpoint
      (x := x) b d a c (mul_neg_of_neg_of_pos hdcB hdcA)

/-- The longest-edge induction has precisely the three incidence cases used
by Folkman--Graham: no incident triangle, one incident triangle, or two. -/
theorem exists_longest_edge_incidence_cases
    (hne : K.edges.Nonempty) :
    ∃ e ∈ K.edges,
      (∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) ∧
      ((K.incidentTriangles e).card = 0 ∨
        (K.incidentTriangles e).card = 1 ∨
        (K.incidentTriangles e).card = 2) := by
  obtain ⟨e, he, hmax⟩ := K.exists_longest_edge hne
  have hcard := K.incidentTriangles_card_le_two (K.card_eq_two_of_mem_edges he)
  have hcases : (K.incidentTriangles e).card = 0 ∨
      (K.incidentTriangles e).card = 1 ∨
      (K.incidentTriangles e).card = 2 := by omega
  exact ⟨e, he, hmax, hcases⟩

/-- In the zero-incidence case the longest edge is an isolated one-dimensional
face, so its deletion decreases the Oler functional for unit-separated edges. -/
theorem olerFunctional_deleteLongestEdge_of_zero_incidence
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hzero : (K.incidentTriangles e).card = 0)
    (hlen : 1 ≤ edgeLength (x := x) e) :
    ∃ hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t,
      (K.deleteIsolatedEdge e he hfree).olerFunctional ≤ K.olerFunctional := by
  have hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t := by
    intro t ht het
    have hmem : t ∈ K.incidentTriangles e :=
      K.mem_incidentTriangles_iff.mpr ⟨ht, het⟩
    have hpos : 0 < (K.incidentTriangles e).card :=
      Finset.card_pos.mpr ⟨t, hmem⟩
    omega
  refine ⟨hfree, ?_⟩
  exact K.olerFunctional_deleteIsolatedEdge e he hfree hlen

/-- In the two-face case, once the opposite diagonal is known to be at least
as long as the selected longest edge, the four outer sides are dominated by
both diagonals. This isolates the geometric estimate needed after an edge
flip, without assuming that an arbitrary convex quadrilateral has this
property. -/
theorem twoIncidentTriangles_localEstimate_of_flipLength
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hcard : (K.incidentTriangles e).card = 2)
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e)
    (hflip : ∀ a b c d, e = {a, b} →
      ({a, b, c} : Finset (Fin n)) ∈ K.triangles →
      ({a, b, d} : Finset (Fin n)) ∈ K.triangles →
      dist (x c) (x d) ≥ edgeLength (x := x) e) :
    ∃ a b c d,
      e = {a, b} ∧
      ({a, b, c} : Finset (Fin n)) ∈ K.triangles ∧
      ({a, b, d} : Finset (Fin n)) ∈ K.triangles ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      0 < orient (x a) (x d) (x b) ∧ 0 < orient (x a) (x b) (x c) ∧
      (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex ∧
      ({c, d} : Finset (Fin n)) ∉ K.edges ∧
      (∀ s ∈ K.faces, ¬ ({c, d} : Finset (Fin n)) ⊆ s) ∧
      dist (x a) (x d) + dist (x d) (x b) +
          dist (x b) (x c) + dist (x c) (x a) ≤
        4 / Real.sqrt 3 *
          ((orient (x a) (x d) (x b) + orient (x a) (x b) (x c)) / 2) + 2 := by
  obtain ⟨a, b, c, d, heq, htri₁, htri₂, hQ⟩ :=
    K.exists_strictlyConvex_incidentQuadrilateral
      (K.card_eq_two_of_mem_edges he) hcard hmax
  have hquad := hQ.quadrilateral_diagonal_orientations
  have habne : a ≠ b := by intro h; subst b; simp [orient] at hquad
  have hadne : a ≠ d := by intro h; subst d; simp [orient] at hquad
  have hdbne : d ≠ b := by intro h; subst b; simp [orient] at hquad
  have hbcne : b ≠ c := by intro h; subst c; simp [orient] at hquad
  have hcan : c ≠ a := by intro h; subst a; simp [orient] at hquad
  have hcdne : c ≠ d := by
    intro h
    subst d
    have hpos : 0 < orient (x a) (x c) (x b) := by simpa using hquad.1
    rw [orient_swap₂₃] at hpos
    linarith [hquad.2.1]
  have houter (u v : Fin n) (huv : ({u, v} : Finset (Fin n)) ∈ K.edges) :
      1 ≤ dist (x u) (x v) ∧ dist (x u) (x v) ≤ edgeLength (x := x) e := by
    have hlen' := hlen {u, v} huv
    have hmax' := hmax {u, v} huv
    have hcard' := K.card_eq_two_of_mem_edges huv
    have huvne : u ≠ v := by
      intro huvne
      subst v
      simp at hcard'
    rw [edgeLength_pair_eq_dist huvne] at hlen' hmax'
    exact ⟨hlen', hmax'⟩
  have hadcard : ({a, d} : Finset (Fin n)).card = 2 := by simp [hadne]
  have hdbcard : ({d, b} : Finset (Fin n)).card = 2 := by simp [hdbne]
  have hbcCard : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbcne]
  have hcacard : ({c, a} : Finset (Fin n)).card = 2 := by simp [hcan]
  have hadedge := K.edge_face_of_triangle htri₂ (by simp) hadcard
  have hdbedge := K.edge_face_of_triangle htri₂ (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp)
    hdbcard
  have hbcedge := K.edge_face_of_triangle htri₁ (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp)
    hbcCard
  have hcaedge := K.edge_face_of_triangle htri₁ (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp)
    hcacard
  have had := houter a d hadedge
  have hdb := houter d b hdbedge
  have hbc := houter b c hbcedge
  have hca := houter c a hcaedge
  have hcd := hflip a b c d heq htri₁ htri₂
  have habdist : edgeLength (x := x) e = dist (x a) (x b) := by
    rw [heq, edgeLength_pair_eq_dist habne]
  have hresult := hQ.oler_local_estimate_of_both_diagonals_longest
    had.1 hdb.1 hbc.1 hca.1
    (by calc
      dist (x a) (x d) ≤ edgeLength (x := x) e := had.2
      _ = dist (x a) (x b) := habdist)
    (by calc
      dist (x d) (x b) ≤ edgeLength (x := x) e := hdb.2
      _ = dist (x a) (x b) := habdist)
    (by calc
      dist (x b) (x c) ≤ edgeLength (x := x) e := hbc.2
      _ = dist (x a) (x b) := habdist)
    (by calc
      dist (x c) (x a) ≤ edgeLength (x := x) e := hca.2
      _ = dist (x a) (x b) := habdist)
    (le_trans had.2 (by simpa [dist_comm] using hcd))
    (le_trans hdb.2 (by simpa [dist_comm] using hcd))
    (le_trans hbc.2 (by simpa [dist_comm] using hcd))
    (le_trans hca.2 (by simpa [dist_comm] using hcd))
  have hnotedge := otherDiagonal_not_edge_of_strictlyConvex K a b c d
    ⟨habne, hcan.symm, hadne, hbcne, hdbne.symm, hcdne⟩
    (by simpa [heq] using he) hQ
  have hnotface := K.not_subset_face_of_not_edge (by simp [hcdne]) hnotedge
  refine ⟨a, b, c, d, heq, htri₁, htri₂,
    habne, hcan.symm, hbcne, hadne, hdbne.symm, hcdne,
    hquad.1, hquad.2.1, hQ, hnotedge, hnotface, ?_⟩
  simpa [add_comm, add_left_comm, add_assoc] using hresult

/-- A face retained after deleting the two triangles of the old diagonal can
share at most two vertices with the quadrilateral once neither diagonal is
contained in that face. This reduces the later flip-intersection proof to
retained vertices, edges, and triangles with at most one local vertex. -/
theorem retainedFace_intersects_flipQuadrilateral_in_at_most_two_vertices
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (s : Finset (Fin n))
    (hs : s ∈ (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).faces) :
    (s ∩ {a, b, c, d}).card ≤ 2 := by
  have hnotab : ¬ ({a, b} : Finset (Fin n)) ⊆ s :=
    K.not_subset_face_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc s hs
  have hs' : s ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d}) := by
    simpa [deleteInteriorEdgePair] using hs
  have hsK : s ∈ K.faces :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs').2).2).2
  have hnotcd' : ¬ ({c, d} : Finset (Fin n)) ⊆ s :=
    K.not_subset_face_of_not_edge (by simp [hcd]) hnotcd s hsK
  exact card_inter_four_le_two_of_not_opposite_pairs s a b c d
    hab hac had hbc hbd hcd hnotab hnotcd'

/-- If a finite face vertex set lies in one of the two triangles of a fan,
its simplex is the union of its intersections with the two fan triangles.
The proof uses monotonicity of convex hulls and does not require any position
assumptions on vertices outside the quadrilateral. -/
theorem simplexHull_intersections_of_contained_in_fan_triangle
    (a b c d : Fin n) (u : Finset (Fin n))
    (huOld : u ⊆ {a, b, c} ∨ u ⊆ {a, b, d}) :
    simplexHull x u =
      simplexHull x (u ∩ {a, b, c}) ∪ simplexHull x (u ∩ {a, b, d}) := by
  have hmono {s t : Finset (Fin n)} (hst : s ⊆ t) :
      simplexHull x s ⊆ simplexHull x t := by
    unfold simplexHull
    apply convexHull_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hst hi, rfl⟩
  rcases huOld with huABC | huABD
  · have hinter : u ∩ {a, b, c} = u := Finset.inter_eq_left.mpr huABC
    rw [hinter]
    exact (Set.union_eq_left.mpr (hmono (Finset.inter_subset_left))).symm
  · have hinter : u ∩ {a, b, d} = u := Finset.inter_eq_left.mpr huABD
    rw [hinter]
    exact (Set.union_eq_right.mpr (hmono (Finset.inter_subset_left))).symm

/-- Every subset of the four quadrilateral vertices that avoids the new
diagonal is contained in one of the old fan triangles. This conclusion uses
the face restriction on the diagonal, not a general-position assumption. -/
theorem subset_one_old_fan_triangle
    (a b c d : Fin n) (u : Finset (Fin n))
    (hu : u ⊆ {a, b, c, d})
    (hnotcd : ¬ ({c, d} : Finset (Fin n)) ⊆ u) :
    u ⊆ {a, b, c} ∨ u ⊆ {a, b, d} := by
  by_contra h
  have hnotABC : ¬ u ⊆ ({a, b, c} : Finset (Fin n)) := by
    intro hsub
    exact h (Or.inl hsub)
  have hnotABD : ¬ u ⊆ ({a, b, d} : Finset (Fin n)) := by
    intro hsub
    exact h (Or.inr hsub)
  obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hnotABC
  obtain ⟨j, hj, hnj⟩ := Finset.not_subset.mp hnotABD
  have hicorner : i = a ∨ i = b ∨ i = c ∨ i = d := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu hi
  have hieq : i = d := by
    rcases hicorner with hia | hib | hic | hid
    · subst i; exact (hni (by simp)).elim
    · subst i; exact (hni (by simp)).elim
    · subst i; exact (hni (by simp)).elim
    · exact hid
  have hjcorner : j = a ∨ j = b ∨ j = c ∨ j = d := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu hj
  have hjeq : j = c := by
    rcases hjcorner with hja | hjb | hjc | hjd
    · subst j; exact (hnj (by simp)).elim
    · subst j; exact (hnj (by simp)).elim
    · exact hjc
    · subst j; exact (hnj (by simp)).elim
  apply hnotcd
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [← hjeq]
    exact hj
  · rw [← hieq]
    exact hi

/-- With at most two vertices and with both diagonals absent, the common
vertices of a retained face and the quadrilateral lie on one outer side.
This is the finite classification needed to check its intersection with each
new triangle after a flip. -/
theorem subset_one_outer_side
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (u : Finset (Fin n)) (hu : u ⊆ {a, b, c, d}) (hcard : u.card ≤ 2)
    (hnotab : ¬ ({a, b} : Finset (Fin n)) ⊆ u)
    (hnotcd : ¬ ({c, d} : Finset (Fin n)) ⊆ u) :
    u ⊆ {a, c} ∨ u ⊆ {c, b} ∨ u ⊆ {b, d} ∨ u ⊆ {d, a} := by
  classical
  by_cases hzero : u.card = 0
  · have hu0 : u = ∅ := Finset.card_eq_zero.mp hzero
    subst u
    simp
  by_cases hone : u.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
    have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by
      have hmem := hu (by simp : i ∈ ({i} : Finset (Fin n)))
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hi with rfl | rfl | rfl | rfl <;> simp
  · have htwo : u.card = 2 := by omega
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp htwo
    have hi : i = a ∨ i = b ∨ i = c ∨ i = d := by
      have hmem := hu (by simp : i ∈ ({i, j} : Finset (Fin n)))
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hj : j = a ∨ j = b ∨ j = c ∨ j = d := by
      have hmem := hu (by simp : j ∈ ({i, j} : Finset (Fin n)))
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hi with hi | hi | hi | hi <;>
      rcases hj with hj | hj | hj | hj <;>
      simp_all [Finset.subset_iff]

/-- For a retained face, its intersection with the old quadrilateral region
is the simplex on its common vertices. The proof applies the original
complex's exact intersection axiom to each old triangle, then uses the
at-most-two-vertices condition and the absent replacement diagonal to
identify their union. -/
theorem retainedFace_intersects_flipQuadrilateral_eq_commonSimplex
    (a b c d : Fin n) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (s : Finset (Fin n))
    (hs : s ∈ (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).faces) :
    simplexHull x s ∩
        (simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n))) =
      simplexHull x (s ∩ {a, b, c, d}) := by
  have hsK : s ∈ K.faces := by
    have hs' : s ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d}) := by
      simpa [deleteInteriorEdgePair] using hs
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs').2).2).2
  have hnotcd' : ¬ ({c, d} : Finset (Fin n)) ⊆ s :=
    K.not_subset_face_of_not_edge (by simp [hcd]) hnotcd s hsK
  have huQuad : s ∩ {a, b, c, d} ⊆ {a, b, c, d} := Finset.inter_subset_right
  have huFan := subset_one_old_fan_triangle a b c d (s ∩ {a, b, c, d})
    huQuad (by
      intro hsub
      apply hnotcd'
      intro i hi
      have hi' : i ∈ s ∩ {a, b, c, d} := hsub hi
      exact (Finset.mem_inter.mp hi').1)
  have htriFace : ({a, b, c} : Finset (Fin n)) ∈ K.faces :=
    K.triangle_mem_faces ht
  have huFace : ({a, b, d} : Finset (Fin n)) ∈ K.faces :=
    K.triangle_mem_faces hu
  rw [Set.inter_union_distrib_left,
    K.geometric_intersection hsK htriFace,
    K.geometric_intersection hsK huFace]
  have hT1 : (s ∩ {a, b, c, d}) ∩ {a, b, c} = s ∩ {a, b, c} := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hT2 : (s ∩ {a, b, c, d}) ∩ {a, b, d} = s ∩ {a, b, d} := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfan := (simplexHull_intersections_of_contained_in_fan_triangle
    (x := x) a b c d (s ∩ {a, b, c, d}) huFan).symm
  rw [hT1, hT2] at hfan
  exact hfan

/-- The common vertices from the retained-face/quadrilateral intersection
lie on a single outer side. This packages the incidence and missing-diagonal
facts for the subsequent new-triangle intersection argument. -/
theorem retainedFace_commonVertices_subset_outerSide
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (s : Finset (Fin n))
    (hs : s ∈ (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).faces) :
    s ∩ {a, b, c, d} ⊆ {a, c} ∨ s ∩ {a, b, c, d} ⊆ {c, b} ∨
      s ∩ {a, b, c, d} ⊆ {b, d} ∨ s ∩ {a, b, c, d} ⊆ {d, a} := by
  have hnotab : ¬ ({a, b} : Finset (Fin n)) ⊆ s :=
    K.not_subset_face_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc s hs
  have hcard := K.retainedFace_intersects_flipQuadrilateral_in_at_most_two_vertices
    a b c d hab hac had hbc hbd hcd he ht hu hinc hnotcd s hs
  have huQuad : s ∩ {a, b, c, d} ⊆ {a, b, c, d} := Finset.inter_subset_right
  exact subset_one_outer_side a b c d hab hac had hbc hbd hcd
    (s ∩ {a, b, c, d}) huQuad hcard
    (by
      intro hsub
      apply hnotab
      intro i hi
      exact (Finset.mem_inter.mp (hsub hi)).1)
    (by
      intro hsub
      have hs' : s ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d}) := by
        simpa [deleteInteriorEdgePair] using hs
      have hsK : s ∈ K.faces :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs').2).2).2
      have hnotcd' : ¬ ({c, d} : Finset (Fin n)) ⊆ s :=
        K.not_subset_face_of_not_edge (by simp [hcd]) hnotcd s hsK
      apply hnotcd'
      intro i hi
      exact (Finset.mem_inter.mp (hsub hi)).1)

/-- A retained face meets the first replacement triangle in the simplex
spanned by their common vertices. The proof reduces through the common old
quadrilateral and splits only by the four outer sides. -/
theorem retainedFace_intersects_firstFlipTriangle
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex)
    (s : Finset (Fin n))
    (hs : s ∈ (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).faces) :
    simplexHull x s ∩ simplexHull x ({a, c, d} : Finset (Fin n)) =
      simplexHull x (s ∩ {a, c, d}) := by
  let U := s ∩ ({a, b, c, d} : Finset (Fin n))
  have hOld := K.retainedFace_intersects_flipQuadrilateral_eq_commonSimplex
    a b c d hcd he ht hu hinc hnotcd s hs
  have hfans := simplexHull_twoTriangles_eq_of_strictlyConvex x a b c d hSC
  have htriangleInOld : simplexHull x ({a, c, d} : Finset (Fin n)) ⊆
      simplexHull x ({a, b, c} : Finset (Fin n)) ∪
        simplexHull x ({a, b, d} : Finset (Fin n)) := by
    calc
      _ ⊆ simplexHull x ({a, c, d} : Finset (Fin n)) ∪
          simplexHull x ({b, c, d} : Finset (Fin n)) := Set.subset_union_left
      _ = _ := hfans.symm
  have hreduce : simplexHull x s ∩ simplexHull x ({a, c, d} : Finset (Fin n)) =
      (simplexHull x s ∩
        (simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n)))) ∩
        simplexHull x ({a, c, d} : Finset (Fin n)) := by
    ext p
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hps, hpt⟩
      exact ⟨⟨hps, htriangleInOld hpt⟩, hpt⟩
    · rintro ⟨⟨hps, _⟩, hpt⟩
      exact ⟨hps, hpt⟩
  have hside := K.retainedFace_commonVertices_subset_outerSide
    a b c d hab hac had hbc hbd hcd he ht hu hinc hnotcd s hs
  obtain ⟨hBD, hBC, hAC, hAD⟩ := newFlipTriangle_outerSide_intersections
    (x := x) a b c d hSC
  have hUtriangle : simplexHull x U ∩
      simplexHull x ({a, c, d} : Finset (Fin n)) =
      simplexHull x (U ∩ {a, c, d}) := by
    rcases hside with hACside | hBCside | hBDside | hADside
    · have hsub : U ⊆ ({a, c, d} : Finset (Fin n)) := by
        intro i hi
        have hi' := hACside hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
        tauto
      exact simplexHull_inter_triangle_of_subset (x := x) U
        ({a, c, d} : Finset (Fin n)) hsub
    · exact simplexHull_subset_edge_inter_triangle (x := x) (b := c) (c := b) (t := {a, c, d}) (u := U)
        (by exact hbc.symm) K.vertices_injective hBCside (by simp)
        (by simpa [Finset.pair_comm] using hBC)
    · exact simplexHull_subset_edge_inter_triangle (x := x) (b := d) (c := b) (t := {a, c, d}) (u := U)
        (by exact hbd.symm) K.vertices_injective
        (by simpa [U, Finset.pair_comm] using hBDside) (by simp)
        (by simpa [Finset.pair_comm] using hBD)
    · have hsub : U ⊆ ({a, c, d} : Finset (Fin n)) := by
        intro i hi
        have hi' := hADside hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
        tauto
      exact simplexHull_inter_triangle_of_subset (x := x) U
        ({a, c, d} : Finset (Fin n)) hsub
  have hUeq : U ∩ {a, c, d} = s ∩ {a, c, d} := by
    ext i
    simp only [U, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hreduce, hOld, hUtriangle, hUeq]

/-- The retained-face intersection statement for the second replacement
triangle, with the same reduction to the retained outer side. -/
theorem retainedFace_intersects_secondFlipTriangle
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex)
    (s : Finset (Fin n))
    (hs : s ∈ (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).faces) :
    simplexHull x s ∩ simplexHull x ({b, c, d} : Finset (Fin n)) =
      simplexHull x (s ∩ {b, c, d}) := by
  let U := s ∩ ({a, b, c, d} : Finset (Fin n))
  have hOld := K.retainedFace_intersects_flipQuadrilateral_eq_commonSimplex
    a b c d hcd he ht hu hinc hnotcd s hs
  have hfans := simplexHull_twoTriangles_eq_of_strictlyConvex x a b c d hSC
  have htriangleInOld : simplexHull x ({b, c, d} : Finset (Fin n)) ⊆
      simplexHull x ({a, b, c} : Finset (Fin n)) ∪
        simplexHull x ({a, b, d} : Finset (Fin n)) := by
    calc
      _ ⊆ simplexHull x ({a, c, d} : Finset (Fin n)) ∪
          simplexHull x ({b, c, d} : Finset (Fin n)) := Set.subset_union_right
      _ = _ := hfans.symm
  have hreduce : simplexHull x s ∩ simplexHull x ({b, c, d} : Finset (Fin n)) =
      (simplexHull x s ∩
        (simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n)))) ∩
        simplexHull x ({b, c, d} : Finset (Fin n)) := by
    ext p
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hps, hpt⟩
      exact ⟨⟨hps, htriangleInOld hpt⟩, hpt⟩
    · rintro ⟨⟨hps, _⟩, hpt⟩
      exact ⟨hps, hpt⟩
  have hside := K.retainedFace_commonVertices_subset_outerSide
    a b c d hab hac had hbc hbd hcd he ht hu hinc hnotcd s hs
  obtain ⟨hBD, hBC, hAC, hAD⟩ := newFlipTriangle_outerSide_intersections
    (x := x) a b c d hSC
  have hUtriangle : simplexHull x U ∩
      simplexHull x ({b, c, d} : Finset (Fin n)) =
      simplexHull x (U ∩ {b, c, d}) := by
    rcases hside with hACside | hBCside | hBDside | hADside
    · exact simplexHull_subset_edge_inter_triangle (x := x) (b := c) (c := a)
        (t := {b, c, d}) (u := U) hac.symm K.vertices_injective
        (by simpa [U, Finset.pair_comm] using hACside) (by simp)
        (by simpa [Finset.pair_comm] using hAC)
    · have hsub : U ⊆ ({b, c, d} : Finset (Fin n)) := by
        intro i hi
        have hi' := hBCside hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
        tauto
      exact simplexHull_inter_triangle_of_subset (x := x) U
        ({b, c, d} : Finset (Fin n)) hsub
    · have hsub : U ⊆ ({b, c, d} : Finset (Fin n)) := by
        intro i hi
        have hi' := hBDside hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
        tauto
      exact simplexHull_inter_triangle_of_subset (x := x) U
        ({b, c, d} : Finset (Fin n)) hsub
    · exact simplexHull_subset_edge_inter_triangle (x := x) (b := d) (c := a)
        (t := {b, c, d}) (u := U) (by exact had.symm) K.vertices_injective
        (by simpa [U, Finset.pair_comm] using hADside) (by simp)
        (by simpa [Finset.pair_comm] using hAD)
  have hUeq : U ∩ {b, c, d} = s ∩ {b, c, d} := by
    ext i
    simp only [U, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hreduce, hOld, hUtriangle, hUeq]

/-- A retained face intersects the replacement diagonal in precisely its
common vertices with that diagonal. The proof first passes through one new
triangle, then uses that retained vertices lie on an outer side. -/
theorem retainedFace_intersects_newFlipDiagonal
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex)
    (s : Finset (Fin n))
    (hs : s ∈ (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).faces) :
    simplexHull x s ∩ simplexHull x ({c, d} : Finset (Fin n)) =
      simplexHull x (s ∩ {c, d}) := by
  let U := s ∩ ({a, b, c, d} : Finset (Fin n))
  let U₁ := s ∩ ({a, c, d} : Finset (Fin n))
  have hfirst := K.retainedFace_intersects_firstFlipTriangle
    a b c d hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC s hs
  have hdiagonal := newFlipTriangles_inter_eq_diagonal (x := x) a b c d hSC
  have hreduce : simplexHull x s ∩ simplexHull x ({c, d} : Finset (Fin n)) =
      (simplexHull x s ∩ simplexHull x ({a, c, d} : Finset (Fin n))) ∩
        simplexHull x ({b, c, d} : Finset (Fin n)) := by
    rw [← hdiagonal]
    ext p
    simp only [Set.mem_inter_iff]
    tauto
  have hside := K.retainedFace_commonVertices_subset_outerSide
    a b c d hab hac had hbc hbd hcd he ht hu hinc hnotcd s hs
  obtain ⟨hBD, hBC, hAC, hAD⟩ := newFlipTriangle_outerSide_intersections
    (x := x) a b c d hSC
  have hU₁U : U₁ ⊆ U := by
    intro i hi
    change i ∈ s ∩ ({a, c, d} : Finset (Fin n)) at hi
    change i ∈ s ∩ ({a, b, c, d} : Finset (Fin n))
    apply Finset.mem_inter.mpr
    refine ⟨(Finset.mem_inter.mp hi).1, ?_⟩
    have hi' := (Finset.mem_inter.mp hi).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
    tauto
  have hUtriangle : simplexHull x U₁ ∩
      simplexHull x ({b, c, d} : Finset (Fin n)) =
      simplexHull x (U₁ ∩ {b, c, d}) := by
    rcases hside with hACside | hBCside | hBDside | hADside
    · exact simplexHull_subset_edge_inter_triangle (x := x) (b := c) (c := a)
        (t := {b, c, d}) (u := U₁) hac.symm K.vertices_injective
        (by
          intro i hi
          have hiU : i ∈ U := hU₁U hi
          have hi' := hACside hiU
          simpa [Finset.pair_comm] using hi')
        (by simp) (by simpa [Finset.pair_comm] using hAC)
    · have hsub : U₁ ⊆ ({b, c, d} : Finset (Fin n)) := by
        intro i hi
        have hiU : i ∈ U := hU₁U hi
        have hi' := hBCside hiU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
        rcases hi' with hi' | hi'
        · subst i
          simp
        · subst i
          simp
      exact simplexHull_inter_triangle_of_subset (x := x) U₁
        ({b, c, d} : Finset (Fin n)) hsub
    · have hsub : U₁ ⊆ ({b, c, d} : Finset (Fin n)) := by
        intro i hi
        have hiU : i ∈ U := hU₁U hi
        have hi' := hBDside hiU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi' ⊢
        rcases hi' with hi' | hi'
        · subst i
          simp
        · subst i
          simp
      exact simplexHull_inter_triangle_of_subset (x := x) U₁
        ({b, c, d} : Finset (Fin n)) hsub
    · exact simplexHull_subset_edge_inter_triangle (x := x) (b := d) (c := a)
        (t := {b, c, d}) (u := U₁) had.symm K.vertices_injective
        (by
          intro i hi
          have hiU : i ∈ U := hU₁U hi
          have hi' := hADside hiU
          simpa [Finset.pair_comm] using hi')
        (by simp) (by simpa [Finset.pair_comm] using hAD)
  have hUeq : U₁ ∩ {b, c, d} = s ∩ {c, d} := by
    simp [U₁, Finset.inter_assoc, hab, hac, had, hbc, hbd]
  rw [hreduce, hfirst, hUtriangle, hUeq]

/-- The four outer sides of an interior edge pair remain faces after deleting
the diagonal and its incident triangles. -/
theorem outerEdges_mem_deleteInteriorEdgePair
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}}) :
    ({a, c} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces ∧
    ({b, c} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces ∧
    ({b, d} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces ∧
    ({a, d} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces := by
  have hAC : ({a, c} : Finset (Fin n)) ∈ K.faces :=
    K.face_closed (K.triangle_mem_faces ht) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with hi | hi
      · subst i; simp
      · subst i; simp) (by simp)
  have hBC : ({b, c} : Finset (Fin n)) ∈ K.faces :=
    K.face_closed (K.triangle_mem_faces ht) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with hi | hi
      · subst i; simp
      · subst i; simp) (by simp)
  have hBD : ({b, d} : Finset (Fin n)) ∈ K.faces :=
    K.face_closed (K.triangle_mem_faces hu) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with hi | hi
      · subst i; simp
      · subst i; simp) (by simp)
  have hAD : ({a, d} : Finset (Fin n)) ∈ K.faces :=
    K.face_closed (K.triangle_mem_faces hu) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with hi | hi
      · subst i; simp
      · subst i; simp) (by simp)
  have hACneE : ({a, c} : Finset (Fin n)) ≠ {a, b} := by
    intro h
    have hc : c ∈ ({a, c} : Finset (Fin n)) := by simp
    rw [h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hca | hcb
    · exact hac.symm hca
    · exact hbc.symm hcb
  have hBCneE : ({b, c} : Finset (Fin n)) ≠ {a, b} := by
    intro h
    have hc : c ∈ ({b, c} : Finset (Fin n)) := by simp
    rw [h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hca | hcb
    · exact hac.symm hca
    · exact hbc.symm hcb
  have hBDneE : ({b, d} : Finset (Fin n)) ≠ {a, b} := by
    intro h
    have hd : d ∈ ({b, d} : Finset (Fin n)) := by simp
    rw [h] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hda | hdb
    · exact had.symm hda
    · exact hbd.symm hdb
  have hADneE : ({a, d} : Finset (Fin n)) ≠ {a, b} := by
    intro h
    have hd : d ∈ ({a, d} : Finset (Fin n)) := by simp
    rw [h] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hda | hdb
    · exact had.symm hda
    · exact hbd.symm hdb
  have hACcard : ({a, c} : Finset (Fin n)).card = 2 := by simp [hac]
  have hBCcard : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbc]
  have hBDcard : ({b, d} : Finset (Fin n)).card = 2 := by simp [hbd]
  have hADcard : ({a, d} : Finset (Fin n)).card = 2 := by simp [had]
  have hABCcard : ({a, b, c} : Finset (Fin n)).card = 3 := by simp [hab, hac, hbc]
  have hABDcard : ({a, b, d} : Finset (Fin n)).card = 3 := by simp [hab, had, hbd]
  have hACneT : ({a, c} : Finset (Fin n)) ≠ {a, b, c} := by
    intro h; rw [h] at hACcard; omega
  have hACneU : ({a, c} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h; rw [h] at hACcard; omega
  have hBCneT : ({b, c} : Finset (Fin n)) ≠ {a, b, c} := by
    intro h; rw [h] at hBCcard; omega
  have hBCneU : ({b, c} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h; rw [h] at hBCcard; omega
  have hBDneT : ({b, d} : Finset (Fin n)) ≠ {a, b, c} := by
    intro h; rw [h] at hBDcard; omega
  have hBDneU : ({b, d} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h; rw [h] at hBDcard; omega
  have hADneT : ({a, d} : Finset (Fin n)) ≠ {a, b, c} := by
    intro h; rw [h] at hADcard; omega
  have hADneU : ({a, d} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h; rw [h] at hADcard; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change {a, c} ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d})
    simp only [Finset.mem_erase]
    exact ⟨hACneU, hACneT, hACneE, hAC⟩
  · change {b, c} ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d})
    simp only [Finset.mem_erase]
    exact ⟨hBCneU, hBCneT, hBCneE, hBC⟩
  · change {b, d} ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d})
    simp only [Finset.mem_erase]
    exact ⟨hBDneU, hBDneT, hBDneE, hBD⟩
  · change {a, d} ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d})
    simp only [Finset.mem_erase]
    exact ⟨hADneU, hADneT, hADneE, hAD⟩

/-- The four vertices of the replacement quadrilateral remain as singleton
faces after deleting the old diagonal and its incident triangles. -/
theorem outerVertices_mem_deleteInteriorEdgePair
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}}) :
    ({a} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces ∧
    ({b} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces ∧
    ({c} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces ∧
    ({d} : Finset (Fin n)) ∈
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).faces := by
  have ⟨hAC, hBC, hBD, hAD⟩ := K.outerEdges_mem_deleteInteriorEdgePair
    a b c d hab hac had hbc hbd he ht hu hinc
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).face_closed hAC (by intro i hi; simp only [Finset.mem_singleton] at hi ⊢; simp [hi]) (by simp)
  · exact (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).face_closed hBC (by intro i hi; simp only [Finset.mem_singleton] at hi ⊢; simp [hi]) (by simp)
  · exact (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).face_closed hAC (by intro i hi; simp only [Finset.mem_singleton] at hi ⊢; simp [hi]) (by simp)
  · exact (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
      he ht hu hinc).face_closed hBD (by intro i hi; simp only [Finset.mem_singleton] at hi ⊢; simp [hi]) (by simp)

/-- Replace an interior diagonal and its incident triangle pair by the other
diagonal and its two triangles. The full nonempty subface families make
closure automatic; the affine and geometric axioms are inherited from the
two replacement triangles and the flip intersection lemmas. -/
def flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    PlanarSimplicialComplex x := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let A := ({a, c, d} : Finset (Fin n))
  let B := ({b, c, d} : Finset (Fin n))
  let FA := A.powerset.erase ∅
  let FB := B.powerset.erase ∅
  let F := L.faces ∪ (FA ∪ FB)
  have hAI := newFlipTriangles_affineIndependent (x := x) a b c d
    hac had hbc hbd hcd hSC
  have hretA (s w : Finset (Fin n)) (hs : s ∈ L.faces) (hw : w ⊆ A) :
      simplexHull x s ∩ simplexHull x w = simplexHull x (s ∩ w) := by
    have hfull := K.retainedFace_intersects_firstFlipTriangle
      a b c d hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC s hs
    have hmono : simplexHull x w ⊆ simplexHull x A := by
      unfold simplexHull
      apply convexHull_mono
      rintro p ⟨i, hi, rfl⟩
      exact ⟨i, hw hi, rfl⟩
    have hreduce : simplexHull x s ∩ simplexHull x w =
        (simplexHull x s ∩ simplexHull x A) ∩ simplexHull x w := by
      ext p
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hps, hpw⟩
        exact ⟨⟨hps, hmono hpw⟩, hpw⟩
      · rintro ⟨⟨hps, _⟩, hpw⟩
        exact ⟨hps, hpw⟩
    have hsub : s ∩ A ⊆ A := Finset.inter_subset_right
    have hfin : (s ∩ A) ∩ w = s ∩ w := by
      ext i
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨⟨his, _⟩, hiw⟩
        exact ⟨his, hiw⟩
      · rintro ⟨his, hiw⟩
        exact ⟨⟨his, hw hiw⟩, hiw⟩
    rw [hreduce, hfull]
    rw [simplexHull_inter_subfaces_of_affineIndependent
      (x := x) (s ∩ A) w A hsub hw L.vertices_injective hAI.1]
    rw [hfin]
  have hretB (s w : Finset (Fin n)) (hs : s ∈ L.faces) (hw : w ⊆ B) :
      simplexHull x s ∩ simplexHull x w = simplexHull x (s ∩ w) := by
    have hfull := K.retainedFace_intersects_secondFlipTriangle
      a b c d hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC s hs
    have hmono : simplexHull x w ⊆ simplexHull x B := by
      unfold simplexHull
      apply convexHull_mono
      rintro p ⟨i, hi, rfl⟩
      exact ⟨i, hw hi, rfl⟩
    have hreduce : simplexHull x s ∩ simplexHull x w =
        (simplexHull x s ∩ simplexHull x B) ∩ simplexHull x w := by
      ext p
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hps, hpw⟩
        exact ⟨⟨hps, hmono hpw⟩, hpw⟩
      · rintro ⟨⟨hps, _⟩, hpw⟩
        exact ⟨hps, hpw⟩
    have hsub : s ∩ B ⊆ B := Finset.inter_subset_right
    have hfin : (s ∩ B) ∩ w = s ∩ w := by
      ext i
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨⟨his, _⟩, hiw⟩
        exact ⟨his, hiw⟩
      · rintro ⟨his, hiw⟩
        exact ⟨⟨his, hw hiw⟩, hiw⟩
    rw [hreduce, hfull]
    rw [simplexHull_inter_subfaces_of_affineIndependent
      (x := x) (s ∩ B) w B hsub hw L.vertices_injective hAI.2]
    rw [hfin]
  have hcase (s : Finset (Fin n)) (hs : s ∈ F) :
      s ∈ L.faces ∨ s ⊆ A ∨ s ⊆ B := by
    change s ∈ L.faces ∪ (FA ∪ FB) at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact Or.inl hsL
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · exact Or.inr (Or.inl (Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2))
      · exact Or.inr (Or.inr (Finset.mem_powerset.mp (Finset.mem_erase.mp hsB).2))
  refine {
    faces := F
    vertices_injective := K.vertices_injective
    face_nonempty := ?_
    face_card_le_three := ?_
    face_affineIndependent := ?_
    face_closed := ?_
    geometric_intersection := ?_ }
  · intro s hs
    change s ∈ L.faces ∪ (FA ∪ FB) at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact L.face_nonempty hsL
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hsA).1
      · exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hsB).1
  · intro s hs
    change s ∈ L.faces ∪ (FA ∪ FB) at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact L.face_card_le_three hsL
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · calc
          s.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2)
          _ = 3 := by simp [A, hac, had, hcd]
      · calc
          s.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp hsB).2)
          _ = 3 := by simp [B, hbc, hbd, hcd]
  · intro s hs
    change s ∈ L.faces ∪ (FA ∪ FB) at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact L.face_affineIndependent hsL
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · exact affineIndependent_finset_subset (x := x) s A
          (Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2) hAI.1
      · exact affineIndependent_finset_subset (x := x) s B
          (Finset.mem_powerset.mp (Finset.mem_erase.mp hsB).2) hAI.2
  · intro s t hs hst htne
    change s ∈ L.faces ∪ (FA ∪ FB) at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact Finset.mem_union.mpr (Or.inl (L.face_closed hsL hst htne))
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · have hsA' := Finset.mem_erase.mp hsA
        have hsub : t ⊆ A := hst.trans (Finset.mem_powerset.mp hsA'.2)
        have htne' : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp htne
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_union.mpr
            (Or.inl (Finset.mem_erase.mpr ⟨htne', Finset.mem_powerset.mpr hsub⟩))))
      · have hsB' := Finset.mem_erase.mp hsB
        have hsub : t ⊆ B := hst.trans (Finset.mem_powerset.mp hsB'.2)
        have htne' : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp htne
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_union.mpr
            (Or.inr (Finset.mem_erase.mpr ⟨htne', Finset.mem_powerset.mpr hsub⟩))))
  · intro s t hs ht
    rcases hcase s hs with hsL | hsA | hsB
    · rcases hcase t ht with htL | htA | htB
      · exact L.geometric_intersection hsL htL
      · exact hretA s t hsL htA
      · exact hretB s t hsL htB
    · rcases hcase t ht with htL | htA | htB
      · calc
          simplexHull x s ∩ simplexHull x t = simplexHull x t ∩ simplexHull x s := Set.inter_comm _ _
          _ = simplexHull x (t ∩ s) := hretA t s htL hsA
          _ = simplexHull x (s ∩ t) := by rw [Finset.inter_comm]
      · exact simplexHull_inter_subfaces_of_affineIndependent
          (x := x) s t A hsA htA L.vertices_injective hAI.1
      · exact simplexHull_inter_subfaces_of_flipTriangles
          (x := x) a b c d s t hsA htB L.vertices_injective hSC
          hab hac had hbc hbd hcd
    · rcases hcase t ht with htL | htA | htB
      · calc
          simplexHull x s ∩ simplexHull x t = simplexHull x t ∩ simplexHull x s := Set.inter_comm _ _
          _ = simplexHull x (t ∩ s) := hretB t s htL hsB
          _ = simplexHull x (s ∩ t) := by rw [Finset.inter_comm]
      · calc
          simplexHull x s ∩ simplexHull x t = simplexHull x t ∩ simplexHull x s := Set.inter_comm _ _
          _ = simplexHull x (t ∩ s) := simplexHull_inter_subfaces_of_flipTriangles
            (x := x) a b c d t s htA hsB L.vertices_injective hSC
            hab hac had hbc hbd hcd
          _ = simplexHull x (s ∩ t) := by rw [Finset.inter_comm]
      · exact simplexHull_inter_subfaces_of_affineIndependent
          (x := x) s t B hsB htB L.vertices_injective hAI.2

/-- An edge flip preserves the finite vertex-index set. The deleted complex
already has the original singleton faces, and the added subfaces use only the
four existing quadrilateral vertices. -/
theorem vertexIndices_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).vertexIndices = K.vertexIndices := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  have hLvertices : L.vertices = K.vertices :=
    (K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc).1
  have hLindices : L.vertexIndices = K.vertexIndices := by
    rw [L.vertexIndices_eq_biUnion_vertices, K.vertexIndices_eq_biUnion_vertices,
      hLvertices]
  have houter := K.outerVertices_mem_deleteInteriorEdgePair
    a b c d hab hac had hbc hbd he ht hu hinc
  have hsingletonIndex {v : Fin n} (hv : ({v} : Finset (Fin n)) ∈ L.faces) :
      v ∈ K.vertexIndices := by
    rw [← hLindices]
    exact L.mem_vertexIndices_of_mem_face hv (by simp)
  have hLsubset : L.faces ⊆ M.faces := by
    intro s hs
    change s ∈ L.faces ∪ _
    exact Finset.mem_union.mpr (Or.inl hs)
  have hforward : K.vertexIndices ⊆ M.vertexIndices := by
    rw [← hLindices]
    intro i hi
    obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hi
    exact M.mem_vertexIndices_of_mem_face (hLsubset hv) hiv
  have hcase (s : Finset (Fin n)) (hs : s ∈ M.faces) :
      s ∈ L.faces ∨ s ⊆ ({a, c, d} : Finset (Fin n)) ∨
        s ⊆ ({b, c, d} : Finset (Fin n)) := by
    change s ∈ L.faces ∪ _ at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact Or.inl hsL
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · exact Or.inr (Or.inl (Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2))
      · exact Or.inr (Or.inr (Finset.mem_powerset.mp (Finset.mem_erase.mp hsB).2))
  have hback : M.vertexIndices ⊆ K.vertexIndices := by
    intro i hi
    obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hi
    rcases hcase s hs with hsL | hsA | hsB
    · rw [← hLindices]
      exact L.mem_vertexIndices_of_mem_face hsL his
    · have his' := hsA his
      simp only [Finset.mem_insert, Finset.mem_singleton] at his'
      rcases his' with his' | his' | his'
      · subst i
        exact hsingletonIndex houter.1
      · subst i
        exact hsingletonIndex houter.2.2.1
      · subst i
        exact hsingletonIndex houter.2.2.2
    · have his' := hsB his
      simp only [Finset.mem_insert, Finset.mem_singleton] at his'
      rcases his' with his' | his' | his'
      · subst i
        exact hsingletonIndex houter.2.1
      · subst i
        exact hsingletonIndex houter.2.2.1
      · subst i
        exact hsingletonIndex houter.2.2.2
  exact Finset.Subset.antisymm hback hforward

/-- The edge-flipped complex has the same geometric realization. The old
fan is covered by the new fan, and every retained or added subface lies in
one of those regions. -/
theorem realization_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).realization = K.realization := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  let A := ({a, c, d} : Finset (Fin n))
  let B := ({b, c, d} : Finset (Fin n))
  let FA := A.powerset.erase ∅
  let FB := B.powerset.erase ∅
  have hLM : L.faces ⊆ M.faces := by
    intro s hs
    change s ∈ L.faces ∪ _
    exact Finset.mem_union.mpr (Or.inl hs)
  have hAinM : A ∈ M.faces := by
    change A ∈ L.faces ∪ (FA ∪ FB)
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    left
    change A ∈ A.powerset.erase ∅
    apply Finset.mem_erase.mpr
    exact ⟨by simp [A], Finset.mem_powerset_self A⟩
  have hBinM : B ∈ M.faces := by
    change B ∈ L.faces ∪ (FA ∪ FB)
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    right
    change B ∈ B.powerset.erase ∅
    apply Finset.mem_erase.mpr
    exact ⟨by simp [B], Finset.mem_powerset_self B⟩
  have hcaseM (s : Finset (Fin n)) (hs : s ∈ M.faces) :
      s ∈ L.faces ∨ s ⊆ A ∨ s ⊆ B := by
    change s ∈ L.faces ∪ _ at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact Or.inl hsL
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · exact Or.inr (Or.inl (Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2))
      · exact Or.inr (Or.inr (Finset.mem_powerset.mp (Finset.mem_erase.mp hsB).2))
  have hcaseK (s : Finset (Fin n)) (hs : s ∈ K.faces) :
      s ∈ L.faces ∨ s = {a, b} ∨ s = {a, b, c} ∨ s = {a, b, d} := by
    by_cases hE : s = ({a, b} : Finset (Fin n))
    · exact Or.inr (Or.inl hE)
    · by_cases hT : s = ({a, b, c} : Finset (Fin n))
      · exact Or.inr (Or.inr (Or.inl hT))
      · by_cases hU : s = ({a, b, d} : Finset (Fin n)
        )
        · exact Or.inr (Or.inr (Or.inr hU))
        · apply Or.inl
          change s ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d})
          simp only [Finset.mem_erase]
          exact ⟨hU, hT, hE, hs⟩
  have hfan := simplexHull_twoTriangles_eq_of_strictlyConvex x a b c d hSC
  have hedgeSub : ({a, b} : Finset (Fin n)) ⊆ {a, b, c} := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with hi | hi
    · simp [hi]
    · simp [hi]
  have hedgeMono : simplexHull x ({a, b} : Finset (Fin n)) ⊆
      simplexHull x ({a, b, c} : Finset (Fin n)) := by
    unfold simplexHull
    apply convexHull_mono
    rintro p ⟨i, hi, rfl⟩
    exact ⟨i, hedgeSub hi, rfl⟩
  apply Set.ext
  intro p
  simp only [realization, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hp⟩
    rcases hcaseM s hs with hsL | hsA | hsB
    · have hsK : s ∈ K.faces := by
        change s ∈ (((K.faces.erase {a, b}).erase {a, b, c}).erase {a, b, d}) at hsL
        simp only [Finset.mem_erase] at hsL
        exact hsL.2.2.2
      exact ⟨s, hsK, hp⟩
    · have hmono : simplexHull x s ⊆ simplexHull x A := by
        unfold simplexHull
        apply convexHull_mono
        rintro q ⟨i, hi, rfl⟩
        exact ⟨i, hsA hi, rfl⟩
      have hpOld : p ∈ simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n)) := by
        rw [hfan]
        exact Or.inl (hmono hp)
      rcases hpOld with hpT | hpU
      · exact ⟨{a, b, c}, K.triangle_mem_faces ht, hpT⟩
      · exact ⟨{a, b, d}, K.triangle_mem_faces hu, hpU⟩
    · have hmono : simplexHull x s ⊆ simplexHull x B := by
        unfold simplexHull
        apply convexHull_mono
        rintro q ⟨i, hi, rfl⟩
        exact ⟨i, hsB hi, rfl⟩
      have hpOld : p ∈ simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n)) := by
        rw [hfan]
        exact Or.inr (hmono hp)
      rcases hpOld with hpT | hpU
      · exact ⟨{a, b, c}, K.triangle_mem_faces ht, hpT⟩
      · exact ⟨{a, b, d}, K.triangle_mem_faces hu, hpU⟩
  · rintro ⟨s, hs, hp⟩
    rcases hcaseK s hs with hsL | hsE | hsT | hsU
    · exact ⟨s, hLM hsL, hp⟩
    · have hpEdge : p ∈ simplexHull x ({a, b} : Finset (Fin n)) := by
        simpa [hsE] using hp
      have hpOld : p ∈ simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n)) :=
        Or.inl (hedgeMono hpEdge)
      rw [hfan] at hpOld
      rcases hpOld with hpA | hpB
      · exact ⟨A, hAinM, hpA⟩
      · exact ⟨B, hBinM, hpB⟩
    · have hpOld : p ∈ simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n)) := Or.inl (hsT ▸ hp)
      rw [hfan] at hpOld
      rcases hpOld with hpA | hpB
      · exact ⟨A, hAinM, hpA⟩
      · exact ⟨B, hBinM, hpB⟩
    · have hpOld : p ∈ simplexHull x ({a, b, c} : Finset (Fin n)) ∪
          simplexHull x ({a, b, d} : Finset (Fin n)) := Or.inr (hsU ▸ hp)
      rw [hfan] at hpOld
      rcases hpOld with hpA | hpB
      · exact ⟨A, hAinM, hpA⟩
      · exact ⟨B, hBinM, hpB⟩

private theorem vertices_eq_of_vertexIndices_eq (L : PlanarSimplicialComplex x)
    (hidx : K.vertexIndices = L.vertexIndices) : K.vertices = L.vertices := by
  classical
  ext s
  simp only [PlanarSimplicialComplex.vertices, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hcard⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    have hi : i ∈ K.vertexIndices := K.mem_vertexIndices_of_mem_face hs (by simp)
    rw [hidx] at hi
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.mp hi
    refine ⟨L.face_closed ht ?_ (by simp), by simp⟩
    intro j hj
    have hji : j = i := by simpa using hj
    simpa [hji] using hit
  · rintro ⟨hs, hcard⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    have hi : i ∈ L.vertexIndices := L.mem_vertexIndices_of_mem_face hs (by simp)
    rw [← hidx] at hi
    obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.mp hi
    refine ⟨K.face_closed ht ?_ (by simp), by simp⟩
    intro j hj
    have hji : j = i := by simpa using hj
    simpa [hji] using hit

/-- Replacing one diagonal of a strictly convex quadrilateral preserves the
sum of the areas of its two triangular faces. -/
theorem flipTriangleAreas_eq
    (a b c d : Fin n)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    volume (simplexHull x ({a, b, c} : Finset (Fin n))) +
        volume (simplexHull x ({a, b, d} : Finset (Fin n))) =
      volume (simplexHull x ({a, c, d} : Finset (Fin n))) +
        volume (simplexHull x ({b, c, d} : Finset (Fin n))) := by
  obtain ⟨hADB, hABC, hDBC, hDCA⟩ := hSC.quadrilateral_diagonal_orientations
  have hADC : 0 < orient (x a) (x d) (x c) := by
    simpa [orient_rotate] using hDCA
  have hBCD : 0 < orient (x b) (x c) (x d) := by
    simpa [orient_rotate] using hDBC
  have holdABC : volume (simplexHull x ({a, b, c} : Finset (Fin n))) =
      ENNReal.ofReal (orient (x a) (x b) (x c) / 2) := by
    rw [volume_simplexHull_triple, abs_of_pos hABC]
  have holdABD : volume (simplexHull x ({a, b, d} : Finset (Fin n))) =
      ENNReal.ofReal (orient (x a) (x d) (x b) / 2) := by
    rw [volume_simplexHull_triple, orient_swap₂₃, abs_neg, abs_of_pos hADB]
  have hnewACD : volume (simplexHull x ({a, c, d} : Finset (Fin n))) =
      ENNReal.ofReal (orient (x a) (x d) (x c) / 2) := by
    rw [volume_simplexHull_triple, orient_swap₂₃, abs_neg, abs_of_pos hADC]
  have hnewBCD : volume (simplexHull x ({b, c, d} : Finset (Fin n))) =
      ENNReal.ofReal (orient (x b) (x c) (x d) / 2) := by
    rw [volume_simplexHull_triple, abs_of_pos hBCD]
  rw [holdABC, holdABD, hnewACD, hnewBCD]
  have horient := orient_sum_eq_of_quadrilateral_diagonal
    (a := x a) (b := x d) (c := x b) (d := x c)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hrotate : orient (x d) (x b) (x c) = orient (x b) (x c) (x d) := by
    simp only [orient_def]
    ring
  linarith [horient, hrotate]

/-- A two-element subset of a three-element set is one of its three pairs. -/
theorem card_two_subset_triple_eq_pair {α : Type*} [DecidableEq α]
    (s : Finset α) (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : s ⊆ {a, b, c}) (hcard : s.card = 2) :
    s = {a, b} ∨ s = {a, c} ∨ s = {b, c} := by
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hcard
  rw [hs] at hsub ⊢
  have hi : i = a ∨ i = b ∨ i = c := by
    have hiMem : i ∈ ({i, j} : Finset α) := by simp
    have := hsub hiMem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hj : j = a ∨ j = b ∨ j = c := by
    have hjMem : j ∈ ({i, j} : Finset α) := by simp
    have := hsub hjMem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases hi with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl <;>
    simp_all [Finset.pair_comm]

/-- Every nonempty proper subface of a triangle, except a specified diagonal,
is already present when its three outer sides and vertices are retained. -/
private theorem subface_mem_of_triangle_boundary
    (L : PlanarSimplicialComplex x) (p q r : Fin n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpqFace : ({p, q} : Finset (Fin n)) ∈ L.faces)
    (hprFace : ({p, r} : Finset (Fin n)) ∈ L.faces)
    (hpFace : ({p} : Finset (Fin n)) ∈ L.faces)
    (hqFace : ({q} : Finset (Fin n)) ∈ L.faces)
    (hrFace : ({r} : Finset (Fin n)) ∈ L.faces)
    {s : Finset (Fin n)} (hsub : s ⊆ {p, q, r}) (hne : s.Nonempty)
    (hnotTri : s ≠ {p, q, r}) (hnotDiag : s ≠ {q, r}) : s ∈ L.faces := by
  have hcardle : s.card ≤ 3 := by
    calc
      s.card ≤ ({p, q, r} : Finset (Fin n)).card := Finset.card_le_card hsub
      _ = 3 := by simp [hpq, hpr, hqr]
  have hcardpos : 0 < s.card := Finset.card_pos.mpr hne
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with hcard | hcard | hcard
  · obtain ⟨i, hs⟩ := Finset.card_eq_one.mp hcard
    rw [hs] at hsub ⊢
    have hi : i = p ∨ i = q ∨ i = r := by
      have himem : i ∈ ({p, q, r} : Finset (Fin n)) := hsub (by simp)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using himem
    rcases hi with rfl | rfl | rfl
    · exact hpFace
    · exact hqFace
    · exact hrFace
  · rcases card_two_subset_triple_eq_pair s p q r hpq hpr hqr hsub hcard with
      hpq' | hpr' | hqr'
    · simpa [hpq'] using hpqFace
    · simpa [hpr'] using hprFace
    · exact (hnotDiag hqr').elim
  · have hsEq : s = {p, q, r} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; simp [hpq, hpr, hqr])
    exact (hnotTri hsEq).elim

/-- Once the new diagonal and two replacement triangles are removed, the
remaining face family is precisely the retained complex. -/
private theorem erase_flip_faces_eq_retained
    (M L : PlanarSimplicialComplex x) (a b c d : Fin n)
    (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hfaces : M.faces = L.faces ∪
      ((({a, c, d} : Finset (Fin n)).powerset.erase ∅) ∪
        (({b, c, d} : Finset (Fin n)).powerset.erase ∅)))
    (hcdnotL : ({c, d} : Finset (Fin n)) ∉ L.edges)
    (hAnotL : ({a, c, d} : Finset (Fin n)) ∉ L.faces)
    (hBnotL : ({b, c, d} : Finset (Fin n)) ∉ L.faces)
    (hAC : ({a, c} : Finset (Fin n)) ∈ L.faces)
    (hAD : ({a, d} : Finset (Fin n)) ∈ L.faces)
    (hBC : ({b, c} : Finset (Fin n)) ∈ L.faces)
    (hBD : ({b, d} : Finset (Fin n)) ∈ L.faces)
    (hA : ({a} : Finset (Fin n)) ∈ L.faces)
    (hB : ({b} : Finset (Fin n)) ∈ L.faces)
    (hC : ({c} : Finset (Fin n)) ∈ L.faces)
    (hD : ({d} : Finset (Fin n)) ∈ L.faces) :
    (((M.faces.erase {c, d}).erase {a, c, d}).erase {b, c, d}) = L.faces := by
  classical
  have hcdnotLface : ({c, d} : Finset (Fin n)) ∉ L.faces := by
    intro h
    exact hcdnotL (Finset.mem_filter.mpr ⟨h, by simp [hcd]⟩)
  ext s
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hneB, hneA, hneCD, hs⟩
    rw [hfaces] at hs
    rcases Finset.mem_union.mp hs with hsL | hsNew
    · exact hsL
    · rcases Finset.mem_union.mp hsNew with hsA | hsB
      · have hsub : s ⊆ ({a, c, d} : Finset (Fin n)) :=
          Finset.mem_powerset.mp (Finset.mem_erase.mp hsA).2
        have hnonempty : s.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hsA).1
        exact subface_mem_of_triangle_boundary L a c d hac had hcd
          hAC hAD hA hC hD hsub hnonempty hneA hneCD
      · have hsub : s ⊆ ({b, c, d} : Finset (Fin n)) :=
          Finset.mem_powerset.mp (Finset.mem_erase.mp hsB).2
        have hnonempty : s.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hsB).1
        exact subface_mem_of_triangle_boundary L b c d hbc hbd hcd
          hBC hBD hB hC hD hsub hnonempty hneB hneCD
  · intro hsL
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      subst s
      exact hBnotL hsL
    · intro h
      subst s
      exact hAnotL hsL
    · intro h
      subst s
      exact hcdnotLface hsL
    · rw [hfaces]
      exact Finset.mem_union.mpr (Or.inl hsL)

/-- Erasing the replacement diagonal and replacement triangles from the
edge-flipped face family recovers exactly the retained face family. -/
private theorem flippedDeletion_faces_eq
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC
    let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
    (((M.faces.erase {c, d}).erase {a, c, d}).erase {b, c, d}) = L.faces := by
  classical
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  have hfaces : M.faces = L.faces ∪
      ((({a, c, d} : Finset (Fin n)).powerset.erase ∅) ∪
        (({b, c, d} : Finset (Fin n)).powerset.erase ∅)) := rfl
  have hLedges := K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu hinc
  have hcdnotL : ({c, d} : Finset (Fin n)) ∉ L.edges := by
    rw [hLedges.2.1]
    simp [hnotcd]
  have hAcard : ({a, c, d} : Finset (Fin n)).card = 3 := by simp [hac, had, hcd]
  have hBcard : ({b, c, d} : Finset (Fin n)).card = 3 := by simp [hbc, hbd, hcd]
  have hAnotLtri : ({a, c, d} : Finset (Fin n)) ∉ L.triangles := by
    intro hA
    exact hcdnotL (L.edge_face_of_triangle hA (by simp) (by simp [hcd]))
  have hBnotLtri : ({b, c, d} : Finset (Fin n)) ∉ L.triangles := by
    intro hB
    exact hcdnotL (L.edge_face_of_triangle hB (by simp) (by simp [hcd]))
  have hAnotL : ({a, c, d} : Finset (Fin n)) ∉ L.faces := by
    intro hA
    exact hAnotLtri (Finset.mem_filter.mpr ⟨hA, hAcard⟩)
  have hBnotL : ({b, c, d} : Finset (Fin n)) ∉ L.faces := by
    intro hB
    exact hBnotLtri (Finset.mem_filter.mpr ⟨hB, hBcard⟩)
  have houter := K.outerEdges_mem_deleteInteriorEdgePair
    a b c d hab hac had hbc hbd he ht hu hinc
  have hvertices := K.outerVertices_mem_deleteInteriorEdgePair
    a b c d hab hac had hbc hbd he ht hu hinc
  exact erase_flip_faces_eq_retained M L a b c d hac had hbc hbd hcd
    hfaces hcdnotL hAnotL hBnotL houter.1 houter.2.2.2 houter.2.1
    houter.2.2.1 hvertices.1 hvertices.2.1 hvertices.2.2.1 hvertices.2.2.2

private theorem perimeter_eq_of_faces_eq
    (M L : PlanarSimplicialComplex x) (hfaces : M.faces = L.faces) :
    M.perimeter = L.perimeter := by
  simp [PlanarSimplicialComplex.perimeter, PlanarSimplicialComplex.edges,
    PlanarSimplicialComplex.triangles, PlanarSimplicialComplex.incidentTriangles, hfaces]


/-- A flip adds exactly the new diagonal to the retained edge set. -/
theorem edges_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).edges =
      insert ({c, d} : Finset (Fin n))
        (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
          he ht hu hinc).edges := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  let A := ({a, c, d} : Finset (Fin n))
  let B := ({b, c, d} : Finset (Fin n))
  have hfaces : M.faces = L.faces ∪
      ((A.powerset.erase ∅) ∪ (B.powerset.erase ∅)) := rfl
  have houter := K.outerEdges_mem_deleteInteriorEdgePair
    a b c d hab hac had hbc hbd he ht hu hinc
  have hcdcard : ({c, d} : Finset (Fin n)).card = 2 := by simp [hcd]
  ext f
  simp only [PlanarSimplicialComplex.edges, Finset.mem_filter, Finset.mem_insert]
  constructor
  · intro hf
    have hf' : f ∈ M.faces ∧ f.card = 2 := hf
    rw [hfaces] at hf'
    rcases Finset.mem_union.mp hf'.1 with hfL | hfNew
    · exact Or.inr ⟨hfL, hf'.2⟩
    · rcases Finset.mem_union.mp hfNew with hfA | hfB
      · have hsub : f ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hfA).2
        rcases card_two_subset_triple_eq_pair f a c d hac had hcd hsub hf'.2 with
          hfac | hfacd | hfcd
        · subst f
          exact Or.inr ⟨houter.1, by simp [hac]⟩
        · subst f
          exact Or.inr ⟨houter.2.2.2, by simp [had]⟩
        · exact Or.inl hfcd
      · have hsub : f ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hfB).2
        rcases card_two_subset_triple_eq_pair f b c d hbc hbd hcd hsub hf'.2 with
          hfbc | hfbcd | hfcd
        · subst f
          exact Or.inr ⟨houter.2.1, by simp [hbc]⟩
        · subst f
          exact Or.inr ⟨houter.2.2.1, by simp [hbd]⟩
        · exact Or.inl hfcd
  · rintro (rfl | ⟨hfL, hcard⟩)
    · constructor
      ·
        rw [hfaces]
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_erase.mpr
        constructor
        · simp
        · apply Finset.mem_powerset.mpr
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl <;> simp [A, hcd]
      · exact hcdcard
    · refine ⟨?_, hcard⟩
      rw [hfaces]
      exact Finset.mem_union.mpr (Or.inl hfL)

/-- A flip adds exactly its two new triangular faces. -/
theorem triangles_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).triangles =
      insert ({a, c, d} : Finset (Fin n))
        (insert ({b, c, d} : Finset (Fin n))
          (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
            he ht hu hinc).triangles) := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  let A := ({a, c, d} : Finset (Fin n))
  let B := ({b, c, d} : Finset (Fin n))
  have hfaces : M.faces = L.faces ∪
      ((A.powerset.erase ∅) ∪ (B.powerset.erase ∅)) := rfl
  have hAcard : A.card = 3 := by simp [A, hac, had, hcd]
  have hBcard : B.card = 3 := by simp [B, hbc, hbd, hcd]
  ext f
  simp only [PlanarSimplicialComplex.triangles, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hf, hcard⟩
    rw [hfaces] at hf
    rcases Finset.mem_union.mp hf with hfL | hfNew
    · exact Or.inr (Or.inr ⟨hfL, hcard⟩)
    · rcases Finset.mem_union.mp hfNew with hfA | hfB
      · have hsub : f ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hfA).2
        have heq : f = A := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst f
        exact Or.inl rfl
      · have hsub : f ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hfB).2
        have heq : f = B := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst f
        exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨hfL, hcard⟩)
    · constructor
      · rw [hfaces]
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_erase.mpr
        exact ⟨by simp, Finset.mem_powerset_self A⟩
      · exact hAcard
    · constructor
      · rw [hfaces]
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_erase.mpr
        exact ⟨by simp, Finset.mem_powerset_self B⟩
      · exact hBcard
    · refine ⟨?_, hcard⟩
      rw [hfaces]
      exact Finset.mem_union.mpr (Or.inl hfL)

/-- An edge flip preserves the total area of a finite planar simplicial
complex. Only the two removed and two inserted triangle terms differ. -/
theorem area_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).area = K.area := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  let A := ({a, c, d} : Finset (Fin n))
  let B := ({b, c, d} : Finset (Fin n))
  have htri := K.triangles_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hLedges := K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu hinc
  have hcdnotL : ({c, d} : Finset (Fin n)) ∉ L.edges := by
    rw [hLedges.2.1]
    simp [hnotcd]
  have hAnotL : A ∉ L.triangles := by
    intro hA
    exact hcdnotL (L.edge_face_of_triangle hA (by simp [A]) (by simp [hcd]))
  have hBnotL : B ∉ L.triangles := by
    intro hB
    exact hcdnotL (L.edge_face_of_triangle hB (by simp [B]) (by simp [hcd]))
  have hAB : A ≠ B := by
    intro h
    have haA : a ∈ A := by simp [A]
    rw [h] at haA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at haA
    rcases haA with hab' | hac' | had'
    · exact hab hab'
    · exact hac hac'
    · exact had had'
  have hAinner : A ∉ insert B L.triangles := by simp [hAB, hAnotL]
  have htu : ({a, b, c} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h
    have hc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
    rw [h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hac' | hab' | hcd'
    · exact hac hac'.symm
    · exact hbc hab'.symm
    · exact hcd hcd'
  have hdel := K.area_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu htu hinc
  have hMarea : M.area = L.area + volume (simplexHull x A) +
      volume (simplexHull x B) := by
    rw [area, htri]
    rw [Finset.sum_insert hAinner, Finset.sum_insert hBnotL]
    simp [area, A, B, add_left_comm, add_comm]
  have hlocal := flipTriangleAreas_eq (x := x) a b c d hSC
  calc
    M.area = L.area + volume (simplexHull x A) + volume (simplexHull x B) := hMarea
    _ = L.area + volume (simplexHull x ({a, b, c} : Finset (Fin n))) +
        volume (simplexHull x ({a, b, d} : Finset (Fin n))) := by
          dsimp [A, B]
          simpa [add_assoc] using congrArg (fun z => L.area + z) hlocal.symm
    _ = K.area := hdel

/-- The flip preserves the number of triangular faces. -/
theorem card_triangles_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).triangles.card = K.triangles.card := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let A := ({a, c, d} : Finset (Fin n))
  let B := ({b, c, d} : Finset (Fin n))
  have htri := K.triangles_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hLedges := K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu hinc
  have hcdnotL : ({c, d} : Finset (Fin n)) ∉ L.edges := by
    rw [hLedges.2.1]
    simp [hnotcd]
  have hAcard : A.card = 3 := by simp [A, hac, had, hcd]
  have hBcard : B.card = 3 := by simp [B, hbc, hbd, hcd]
  have hAnotL : A ∉ L.triangles := by
    intro hA
    exact hcdnotL (L.edge_face_of_triangle hA (by simp [A]) (by simp [hcd]))
  have hBnotL : B ∉ L.triangles := by
    intro hB
    exact hcdnotL (L.edge_face_of_triangle hB (by simp [B]) (by simp [hcd]))
  have hAB : A ≠ B := by
    intro h
    have haA : a ∈ A := by simp [A]
    rw [h] at haA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at haA
    rcases haA with hab' | hac' | had'
    · exact hab hab'
    · exact hac hac'
    · exact had had'
  have hAinner : A ∉ insert B L.triangles := by simp [hAB, hAnotL]
  have htu : ({a, b, c} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h
    have hc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
    rw [h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hac' | hab' | hcd'
    · exact hac hac'.symm
    · exact hbc hab'.symm
    · exact hcd hcd'
  have hUmem : ({a, b, d} : Finset (Fin n)) ∈
      K.triangles.erase {a, b, c} := Finset.mem_erase.mpr ⟨Ne.symm htu, hu⟩
  have htriNontrivial : K.triangles.Nontrivial :=
    ⟨{a, b, c}, ht, {a, b, d}, hu, htu⟩
  have htwo : 2 ≤ K.triangles.card := htriNontrivial.two_le_card
  have hLtriCount : L.triangles.card = K.triangles.card - 2 := by
    rw [hLedges.2.2, Finset.card_erase_of_mem hUmem,
      Finset.card_erase_of_mem ht]
    omega
  rw [htri, Finset.card_insert_of_notMem hAinner,
    Finset.card_insert_of_notMem hBnotL, hLtriCount]
  omega

/-- The flip preserves the number of edges. -/
theorem card_edges_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).edges.card = K.edges.card := by
  classical
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  have hflip := K.edges_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hLedges := K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu hinc
  have hcdnotL : ({c, d} : Finset (Fin n)) ∉ L.edges := by
    rw [hLedges.2.1]
    simp [hnotcd]
  have hpos : 0 < K.edges.card := Finset.card_pos.mpr ⟨{a, b}, he⟩
  rw [hflip, Finset.card_insert_of_notMem hcdnotL, hLedges.2.1,
    Finset.card_erase_of_mem he]
  omega

/-- Minimal total edge length forces the replacement diagonal to be at least
as long as the removed diagonal. The minimizer hypothesis is over complexes
with the same vertex indices and geometric realization. -/
theorem flipDiagonal_length_ge_of_minimalComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex)
    (hmin : ∀ M : PlanarSimplicialComplex x,
      M.vertexIndices = K.vertexIndices → M.realization = K.realization →
        K.edgeLengthSum ≤ M.edgeLengthSum) :
    edgeLength (x := x) {a, b} ≤ edgeLength (x := x) {c, d} := by
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  have hvertices := K.vertexIndices_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hrealization := K.realization_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hLedges := K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu hinc
  have hEdges : M.edges = insert ({c, d} : Finset (Fin n))
      (K.edges.erase {a, b}) := by
    calc
      M.edges = insert ({c, d} : Finset (Fin n)) L.edges :=
        K.edges_flipInteriorEdgePairComplex a b c d
          hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
      _ = insert ({c, d} : Finset (Fin n)) (K.edges.erase {a, b}) := by
        rw [hLedges.2.1]
  exact K.edgeLength_le_of_minimal_edgeFlip M hmin hvertices hrealization
    {a, b} {c, d} he hnotcd hEdges

/-- An edge flip preserves Euler characteristic. -/
theorem eulerCharacteristic_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).eulerCharacteristic = K.eulerCharacteristic := by
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  have hindices : M.vertexIndices = K.vertexIndices :=
    K.vertexIndices_flipInteriorEdgePairComplex a b c d
      hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hvertices : M.vertices = K.vertices :=
    (vertices_eq_of_vertexIndices_eq (K := K) (L := M) hindices.symm).symm
  have hedges := K.card_edges_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have htriangles := K.card_triangles_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  simp only [eulerCharacteristic]
  rw [hvertices, hedges, htriangles]

/-- An edge flip preserves the weighted boundary perimeter. The proof deletes
the old and new diagonal pairs in turn; both deletion corrections are the
same four outer side lengths. -/
theorem perimeter_flipInteriorEdgePairComplex
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex) :
    (K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
      he ht hu hinc hnotcd hSC).perimeter = K.perimeter := by
  classical
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  let L := K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d} he ht hu hinc
  let A := ({a, c, d} : Finset (Fin n))
  let B := ({b, c, d} : Finset (Fin n))
  have hLedges := K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu hinc
  have hcdnotL : ({c, d} : Finset (Fin n)) ∉ L.edges := by
    rw [hLedges.2.1]
    simp [hnotcd]
  have hAcard : A.card = 3 := by simp [A, hac, had, hcd]
  have hBcard : B.card = 3 := by simp [B, hbc, hbd, hcd]
  have hAnotL : A ∉ L.triangles := by
    intro hA
    exact hcdnotL (L.edge_face_of_triangle hA (by simp [A]) (by simp [hcd]))
  have hBnotL : B ∉ L.triangles := by
    intro hB
    exact hcdnotL (L.edge_face_of_triangle hB (by simp [B]) (by simp [hcd]))
  have hAB : A ≠ B := by
    intro h
    have haA : a ∈ A := by simp [A]
    rw [h] at haA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at haA
    rcases haA with hab' | hac' | had'
    · exact hab hab'
    · exact hac hac'
    · exact had had'
  have hMedge : ({c, d} : Finset (Fin n)) ∈ M.edges := by
    rw [K.edges_flipInteriorEdgePairComplex a b c d
      hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC]
    simp
  have htri := K.triangles_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hAtri : A ∈ M.triangles := by rw [htri]; simp [A]
  have hBtri : B ∈ M.triangles := by rw [htri]; simp [B]
  have hincNew : M.incidentTriangles {c, d} = {A, B} := by
    change (M.triangles.filter fun t => ({c, d} : Finset (Fin n)) ⊆ t) = {A, B}
    rw [htri]
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨htcase, hsub⟩
      rcases htcase with htA | htB | htL
      · exact Or.inl (by simpa [A] using htA)
      · exact Or.inr (by simpa [B] using htB)
      · exact False.elim (hcdnotL (L.edge_face_of_triangle htL hsub (by simp [hcd])))
    · rintro (htA | htB)
      · subst t
        exact ⟨by simp [A], by simp [A]⟩
      · subst t
        exact ⟨by simp [B], by simp [B]⟩
  let D := M.deleteInteriorEdgePair {c, d} A B hMedge hAtri hBtri hincNew
  have hDfaces : D.faces = L.faces := by
    change (((M.faces.erase {c, d}).erase A).erase B) = L.faces
    simpa [A, B] using K.flippedDeletion_faces_eq a b c d
      hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hDperimeter : D.perimeter = L.perimeter :=
    perimeter_eq_of_faces_eq D L hDfaces
  have htu : ({a, b, c} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h
    have hc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
    rw [h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hac' | hab' | hcd'
    · exact hac hac'.symm
    · exact hbc hab'.symm
    · exact hcd hcd'
  have hOldRec := K.perimeter_deleteInteriorEdgePair
    {a, b} {a, b, c} {a, b, d} he ht hu htu hinc
  have hNewRec := M.perimeter_deleteInteriorEdgePair
    {c, d} A B hMedge hAtri hBtri hAB hincNew
  have hOldCorrection := K.perimeterCorrection_twoTriangles_eq_outerSides
    {a, b} {a, b, c} {a, b, d} he ht hu a b c d rfl rfl rfl
      hab hac hbc had hbd
  have hNewCorrection := M.perimeterCorrection_twoTriangles_eq_outerSides
    {c, d} A B hMedge hAtri hBtri c d a b rfl
      (by ext i; simp [A]; tauto) (by ext i; simp [B]; tauto)
      hcd hac.symm had.symm hbc.symm hbd.symm
  have hCorrection :
      (∑ f ∈ K.edges.erase {a, b},
        ((if f ⊆ ({a, b, c} : Finset (Fin n)) then edgeLength (x := x) f else 0) +
          (if f ⊆ ({a, b, d} : Finset (Fin n)) then edgeLength (x := x) f else 0))) =
      (∑ f ∈ M.edges.erase {c, d},
        ((if f ⊆ A then edgeLength (x := x) f else 0) +
          (if f ⊆ B then edgeLength (x := x) f else 0))) := by
    rw [hOldCorrection, hNewCorrection]
    simp only [dist_comm]
    ring
  rw [hDperimeter] at hNewRec
  rw [← hCorrection] at hNewRec
  linarith

/-- A triangle incident to a longest edge satisfies the local Oler estimate
when all edges have length at least one. The perimeter correction is the sum
of the other two side lengths, and the face measure is its Euclidean area. -/
theorem boundaryTriangle_localEstimate_of_longestEdge
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t})
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) :
    4 / Real.sqrt 3 * (volume (simplexHull x t)).toReal + edgeLength (x := x) e ≥
      ∑ f ∈ K.edges.erase e,
        (if f ⊆ t then edgeLength (x := x) f else 0) := by
  have htinc : t ∈ K.incidentTriangles e := by rw [hinc]; simp
  have hsub : e ⊆ t := (K.mem_incidentTriangles_iff.mp htinc).2
  obtain ⟨a, b, c, heq, hteq, hab, hac, hbc, hcor⟩ :=
    K.perimeterCorrection_eq_outerSideLengths e t he ht hsub
  have htriangle : ({a, b, c} : Finset (Fin n)) ∈ K.triangles := by
    rw [← hteq]
    exact ht
  have hacard : ({a, c} : Finset (Fin n)).card = 2 := by simp [hac]
  have hbcCard : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbc]
  have hacEdge : ({a, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htriangle (by simp) hacard
  have hbcEdge : ({b, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htriangle (by simp) hbcCard
  have hlenAC := hlen {a, c} hacEdge
  have hlenBC := hlen {b, c} hbcEdge
  have hmaxAC := hmax {a, c} hacEdge
  have hmaxBC := hmax {b, c} hbcEdge
  rw [edgeLength_pair_eq_dist hac, heq, edgeLength_pair_eq_dist hab] at hmaxAC
  rw [edgeLength_pair_eq_dist hbc, heq, edgeLength_pair_eq_dist hab] at hmaxBC
  rw [edgeLength_pair_eq_dist hac] at hlenAC
  rw [edgeLength_pair_eq_dist hbc] at hlenBC
  have hlenCA : 1 ≤ dist (x c) (x a) := by simpa [dist_comm] using hlenAC
  have hlenCB : 1 ≤ dist (x c) (x b) := by simpa [dist_comm] using hlenBC
  have hbase : edgeLength (x := x) e = dist (x a) (x b) := by
    rw [heq, edgeLength_pair_eq_dist hab]
  have harea : (volume (simplexHull x t)).toReal =
      |orient (x a) (x b) (x c)| / 2 := by
    rw [hteq, volume_simplexHull_triple (x := x)]
    exact ENNReal.toReal_ofReal (by positivity)
  rcases le_total (dist (x a) (x c)) (dist (x b) (x c)) with hcompare | hcompare
  · have hlocal := oler_triangle_inequality_of_points hlenCA
      (by simpa [dist_comm] using hcompare) hmaxBC
    calc
      4 / Real.sqrt 3 * (volume (simplexHull x t)).toReal + edgeLength (x := x) e
          = 4 / Real.sqrt 3 * (|orient (x a) (x b) (x c)| / 2) +
              dist (x a) (x b) := by rw [harea, hbase]
      _ ≥ dist (x b) (x c) + dist (x c) (x a) := hlocal
      _ = ∑ f ∈ K.edges.erase e,
            (if f ⊆ t then edgeLength (x := x) f else 0) := by
          rw [hcor, dist_comm (x c) (x a)]
          ring
  · have hlocal := oler_triangle_inequality_of_points hlenCB
      (by simpa [dist_comm] using hcompare)
      (by simpa [dist_comm] using hmaxAC)
    have horient : |orient (x b) (x a) (x c)| =
        |orient (x a) (x b) (x c)| := by
      rw [orient_swap₁₂, abs_neg]
    rw [horient, dist_comm (x b) (x a), dist_comm (x c) (x b)] at hlocal
    calc
      4 / Real.sqrt 3 * (volume (simplexHull x t)).toReal + edgeLength (x := x) e
          = 4 / Real.sqrt 3 * (|orient (x a) (x b) (x c)| / 2) +
              dist (x a) (x b) := by rw [harea, hbase]
      _ ≥ dist (x b) (x c) + dist (x a) (x c) := by linarith
      _ = ∑ f ∈ K.edges.erase e,
            (if f ⊆ t then edgeLength (x := x) f else 0) := by rw [hcor]; ring

/-- A longest edge incident to exactly one triangle can be deleted without
increasing the Oler functional, when all edges are 1-separated. -/
theorem olerFunctional_deleteBoundaryTriangle_of_longestEdge
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t})
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) :
    (K.deleteBoundaryTriangle e t he ht hinc).olerFunctional ≤ K.olerFunctional :=
  K.olerFunctional_deleteBoundaryTriangle_of_local e t he ht hinc
    (K.boundaryTriangle_localEstimate_of_longestEdge e t he ht hinc hlen hmax)

/-- The same diagonal comparison follows from the finite constrained
minimization that preserves vertex set, realization, edge count, area,
perimeter, and Euler characteristic. Each invariant is preserved by the
quadrilateral flip, so the flipped complex is an admissible competitor. -/
theorem flipDiagonal_length_ge_of_minimalComplex_with_invariants
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : ({a, b} : Finset (Fin n)) ∈ K.edges)
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hu : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hinc : K.incidentTriangles {a, b} =
      {({a, b, c} : Finset (Fin n)), {a, b, d}})
    (hnotcd : ({c, d} : Finset (Fin n)) ∉ K.edges)
    (hSC : (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex)
    (hmin : ∀ M : PlanarSimplicialComplex x,
      M.vertexIndices = K.vertexIndices → M.realization = K.realization →
      M.edges.card = K.edges.card → M.area = K.area →
      M.perimeter = K.perimeter → M.eulerCharacteristic = K.eulerCharacteristic →
      K.edgeLengthSum ≤ M.edgeLengthSum) :
    edgeLength (x := x) {a, b} ≤ edgeLength (x := x) {c, d} := by
  let M := K.flipInteriorEdgePairComplex a b c d hab hac had hbc hbd hcd
    he ht hu hinc hnotcd hSC
  have hvertices := K.vertexIndices_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hrealization := K.realization_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hedges := K.card_edges_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have harea := K.area_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hperimeter := K.perimeter_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have heuler := K.eulerCharacteristic_flipInteriorEdgePairComplex a b c d
    hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
  have hsum := hmin M hvertices hrealization hedges harea hperimeter heuler
  have hLedges := K.faces_deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
    he ht hu hinc
  have hEdges : M.edges = insert ({c, d} : Finset (Fin n))
      (K.edges.erase {a, b}) := by
    calc
      M.edges = insert ({c, d} : Finset (Fin n))
          (K.deleteInteriorEdgePair {a, b} {a, b, c} {a, b, d}
            he ht hu hinc).edges :=
        K.edges_flipInteriorEdgePairComplex a b c d
          hab hac had hbc hbd hcd he ht hu hinc hnotcd hSC
      _ = insert ({c, d} : Finset (Fin n)) (K.edges.erase {a, b}) := by
        rw [hLedges.2.1]
  exact K.edgeLength_le_of_edgeLengthSum_le_edgeFlip M hsum
    {a, b} {c, d} he hnotcd hEdges


/-- In the two-face case, once the opposite diagonal is known to be at least
as long as the selected longest edge, the four outer sides are dominated by
both diagonals. This isolates the geometric estimate needed after an edge
flip, without assuming that an arbitrary convex quadrilateral has this
property. -/
theorem twoIncidentTriangles_localEstimate_of_minimality
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hcard : (K.incidentTriangles e).card = 2)
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e)
    (hmin : ∀ M : PlanarSimplicialComplex x,
      M.vertexIndices = K.vertexIndices → M.realization = K.realization →
      M.edges.card = K.edges.card → M.area = K.area →
      M.perimeter = K.perimeter → M.eulerCharacteristic = K.eulerCharacteristic →
      K.edgeLengthSum ≤ M.edgeLengthSum) :
    ∃ a b c d,
      e = {a, b} ∧
      ({a, b, c} : Finset (Fin n)) ∈ K.triangles ∧
      ({a, b, d} : Finset (Fin n)) ∈ K.triangles ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      0 < orient (x a) (x d) (x b) ∧ 0 < orient (x a) (x b) (x c) ∧
      (olerQuadrilateralRing (x a) (x d) (x b) (x c)).StrictlyConvex ∧
      ({c, d} : Finset (Fin n)) ∉ K.edges ∧
      (∀ s ∈ K.faces, ¬ ({c, d} : Finset (Fin n)) ⊆ s) ∧
      dist (x a) (x d) + dist (x d) (x b) +
          dist (x b) (x c) + dist (x c) (x a) ≤
        4 / Real.sqrt 3 *
          ((orient (x a) (x d) (x b) + orient (x a) (x b) (x c)) / 2) + 2 := by
  obtain ⟨a, b, c, d, heq, htri₁, htri₂, hQ⟩ :=
    K.exists_strictlyConvex_incidentQuadrilateral
      (K.card_eq_two_of_mem_edges he) hcard hmax
  have hquad := hQ.quadrilateral_diagonal_orientations
  have habne : a ≠ b := by intro h; subst b; simp [orient] at hquad
  have hadne : a ≠ d := by intro h; subst d; simp [orient] at hquad
  have hdbne : d ≠ b := by intro h; subst b; simp [orient] at hquad
  have hbcne : b ≠ c := by intro h; subst c; simp [orient] at hquad
  have hcan : c ≠ a := by intro h; subst a; simp [orient] at hquad
  have hcdne : c ≠ d := by
    intro h
    subst d
    have hpos : 0 < orient (x a) (x c) (x b) := by simpa using hquad.1
    rw [orient_swap₂₃] at hpos
    linarith [hquad.2.1]
  have houter (u v : Fin n) (huv : ({u, v} : Finset (Fin n)) ∈ K.edges) :
      1 ≤ dist (x u) (x v) ∧ dist (x u) (x v) ≤ edgeLength (x := x) e := by
    have hlen' := hlen {u, v} huv
    have hmax' := hmax {u, v} huv
    have hcard' := K.card_eq_two_of_mem_edges huv
    have huvne : u ≠ v := by
      intro huvne
      subst v
      simp at hcard'
    rw [edgeLength_pair_eq_dist huvne] at hlen' hmax'
    exact ⟨hlen', hmax'⟩
  have hadcard : ({a, d} : Finset (Fin n)).card = 2 := by simp [hadne]
  have hdbcard : ({d, b} : Finset (Fin n)).card = 2 := by simp [hdbne]
  have hbcCard : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbcne]
  have hcacard : ({c, a} : Finset (Fin n)).card = 2 := by simp [hcan]
  have hadedge := K.edge_face_of_triangle htri₂ (by simp) hadcard
  have hdbedge := K.edge_face_of_triangle htri₂ (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp)
    hdbcard
  have hbcedge := K.edge_face_of_triangle htri₁ (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp)
    hbcCard
  have hcaedge := K.edge_face_of_triangle htri₁ (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl <;> simp)
    hcacard
  have had := houter a d hadedge
  have hdb := houter d b hdbedge
  have hbc := houter b c hbcedge
  have hca := houter c a hcaedge
  have htriNe : ({a, b, c} : Finset (Fin n)) ≠ {a, b, d} := by
    intro h
    have hc : c ∈ ({a, b, c} : Finset (Fin n)) := by simp
    rw [h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hca | hcb | hcd'
    · exact hcan hca
    · exact hbcne hcb.symm
    · exact hcdne hcd'
  have hmemT : ({a, b, c} : Finset (Fin n)) ∈ K.incidentTriangles e := by
    apply Finset.mem_filter.mpr
    refine ⟨htri₁, ?_⟩
    rw [heq]
    simp
  have hmemU : ({a, b, d} : Finset (Fin n)) ∈ K.incidentTriangles e := by
    apply Finset.mem_filter.mpr
    refine ⟨htri₂, ?_⟩
    rw [heq]
    simp
  have hpairSubset :
      ({({a, b, c} : Finset (Fin n)), {a, b, d}} : Finset (Finset (Fin n)))
        ⊆ K.incidentTriangles e := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hmemT
    · exact hmemU
  have hinc : K.incidentTriangles e =
      {({a, b, c} : Finset (Fin n)), {a, b, d}} := by
    have hp :
        ({({a, b, c} : Finset (Fin n)), {a, b, d}} : Finset (Finset (Fin n))) =
          K.incidentTriangles e :=
      Finset.eq_of_subset_of_card_le hpairSubset (by simp [hcard, htriNe])
    exact hp.symm
  have hnotedge := otherDiagonal_not_edge_of_strictlyConvex K a b c d
    ⟨habne, hcan.symm, hadne, hbcne, hdbne.symm, hcdne⟩
    (by simpa [heq] using he) hQ
  have hdiag := K.flipDiagonal_length_ge_of_minimalComplex_with_invariants
    a b c d habne hcan.symm hadne hbcne hdbne.symm hcdne
    (by simpa [heq] using he) htri₁ htri₂ (by simpa [heq] using hinc)
    hnotedge hQ hmin
  have hdiag' : edgeLength (x := x) e ≤ dist (x c) (x d) := by
    rw [← heq, edgeLength_pair_eq_dist hcdne] at hdiag
    exact hdiag
  have hcd : dist (x c) (x d) ≥ edgeLength (x := x) e := hdiag'
  have habdist : edgeLength (x := x) e = dist (x a) (x b) := by
    rw [heq, edgeLength_pair_eq_dist habne]
  have hresult := hQ.oler_local_estimate_of_both_diagonals_longest
    had.1 hdb.1 hbc.1 hca.1
    (by calc
      dist (x a) (x d) ≤ edgeLength (x := x) e := had.2
      _ = dist (x a) (x b) := habdist)
    (by calc
      dist (x d) (x b) ≤ edgeLength (x := x) e := hdb.2
      _ = dist (x a) (x b) := habdist)
    (by calc
      dist (x b) (x c) ≤ edgeLength (x := x) e := hbc.2
      _ = dist (x a) (x b) := habdist)
    (by calc
      dist (x c) (x a) ≤ edgeLength (x := x) e := hca.2
      _ = dist (x a) (x b) := habdist)
    (le_trans had.2 (by simpa [dist_comm] using hcd))
    (le_trans hdb.2 (by simpa [dist_comm] using hcd))
    (le_trans hbc.2 (by simpa [dist_comm] using hcd))
    (le_trans hca.2 (by simpa [dist_comm] using hcd))
  have hnotedge := otherDiagonal_not_edge_of_strictlyConvex K a b c d
    ⟨habne, hcan.symm, hadne, hbcne, hdbne.symm, hcdne⟩
    (by simpa [heq] using he) hQ
  have hnotface := K.not_subset_face_of_not_edge (by simp [hcdne]) hnotedge
  refine ⟨a, b, c, d, heq, htri₁, htri₂,
    habne, hcan.symm, hbcne, hadne, hdbne.symm, hcdne,
    hquad.1, hquad.2.1, hQ, hnotedge, hnotface, ?_⟩
  simpa [add_comm, add_left_comm, add_assoc] using hresult



/-- The two-face deletion decreases the Oler functional when the selected
edge is longest and the replacement diagonal is no shorter. This is the
complete incidence-two induction step, conditional only on the flip-length
comparison. -/
theorem olerFunctional_deleteLongestEdge_of_two_incident_of_flipLength
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hcard : (K.incidentTriangles e).card = 2)
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e)
    (hflip : ∀ a b c d, e = {a, b} →
      ({a, b, c} : Finset (Fin n)) ∈ K.triangles →
      ({a, b, d} : Finset (Fin n)) ∈ K.triangles →
      dist (x c) (x d) ≥ edgeLength (x := x) e) :
    ∃ a b c d,
      ∃ (htri₁ : ({a, b, c} : Finset (Fin n)) ∈ K.triangles),
      ∃ (htri₂ : ({a, b, d} : Finset (Fin n)) ∈ K.triangles),
      ∃ (hinc : K.incidentTriangles e =
        {({a, b, c} : Finset (Fin n)), {a, b, d}}),
        e = {a, b} ∧
          (K.deleteInteriorEdgePair e {a, b, c} {a, b, d} he htri₁ htri₂ hinc).olerFunctional ≤
            K.olerFunctional := by
  obtain ⟨a, b, c, d, heq, htri₁, htri₂, hab, hac, hbc, had, hbd, hcd,
      horient₁, horient₂, hSC, hnotedge, hnotface, hlocalGeom⟩ :=
    K.twoIncidentTriangles_localEstimate_of_flipLength e he hcard hlen hmax hflip
  let t : Finset (Fin n) := {a, b, c}
  let u : Finset (Fin n) := {a, b, d}
  have htriNe : t ≠ u := by
    intro htu
    have hc : c ∈ t := by simp [t]
    rw [htu] at hc
    simp only [u, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hca | hcb | hcd'
    · exact hac hca.symm
    · exact hbc hcb.symm
    · exact hcd hcd'
  have hmemT : t ∈ K.incidentTriangles e := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simpa [t] using htri₁
    · rw [heq]
      simp [t]
  have hmemU : u ∈ K.incidentTriangles e := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simpa [u] using htri₂
    · rw [heq]
      simp [u]
  have hpairSubset : ({t, u} : Finset (Finset (Fin n))) ⊆ K.incidentTriangles e := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact hmemT
    · exact hmemU
  have hinc : K.incidentTriangles e = {t, u} := by
    have hpairEq : ({t, u} : Finset (Finset (Fin n))) = K.incidentTriangles e :=
      Finset.eq_of_subset_of_card_le hpairSubset (by simp [hcard, htriNe])
    exact hpairEq.symm
  have hcor := K.perimeterCorrection_twoTriangles_eq_outerSides
    e t u he (by simpa [t] using htri₁) (by simpa [u] using htri₂)
    a b c d heq rfl rfl hab hac hbc had hbd
  have hvolT : (volume (simplexHull x t)).toReal =
      orient (x a) (x b) (x c) / 2 := by
    change (volume (simplexHull x ({a, b, c} : Finset (Fin n)))).toReal = _
    rw [volume_simplexHull_triple (x := x) a b c]
    rw [ENNReal.toReal_ofReal (by positivity), abs_of_pos horient₂]
  have habdneg : orient (x a) (x b) (x d) < 0 := by
    rw [orient_swap₂₃] at horient₁
    linarith
  have hvolU : (volume (simplexHull x u)).toReal =
      orient (x a) (x d) (x b) / 2 := by
    change (volume (simplexHull x ({a, b, d} : Finset (Fin n)))).toReal = _
    rw [volume_simplexHull_triple (x := x) a b d]
    rw [ENNReal.toReal_ofReal (by positivity), abs_of_neg habdneg]
    rw [← orient_swap₂₃]
  have hareaSum : (volume (simplexHull x t)).toReal +
      (volume (simplexHull x u)).toReal =
        (orient (x a) (x d) (x b) + orient (x a) (x b) (x c)) / 2 := by
    rw [hvolT, hvolU]
    ring
  have hlocal :
      4 / Real.sqrt 3 *
          ((volume (simplexHull x t)).toReal +
            (volume (simplexHull x u)).toReal) + 2 ≥
        ∑ f ∈ K.edges.erase e,
          ((if f ⊆ t then edgeLength (x := x) f else 0) +
            (if f ⊆ u then edgeLength (x := x) f else 0)) := by
    calc
      _ = 4 / Real.sqrt 3 *
            ((orient (x a) (x d) (x b) + orient (x a) (x b) (x c)) / 2) + 2 := by
              rw [hareaSum]
      _ ≥ dist (x a) (x d) + dist (x d) (x b) +
            dist (x b) (x c) + dist (x c) (x a) := hlocalGeom
      _ = _ := hcor.symm
  have hfunctional := K.olerFunctional_deleteInteriorEdgePair_of_local
    e t u he (by simpa [t] using htri₁) (by simpa [u] using htri₂) htriNe hinc hlocal
  refine ⟨a, b, c, d, (by simpa [t] using htri₁), (by simpa [u] using htri₂),
    ?_, heq, ?_⟩
  · simpa [t, u] using hinc
  · simpa [t, u] using hfunctional

/-- The two-face deletion decreases the Oler functional when the selected
edge is longest and the replacement diagonal is no shorter. This is the
complete incidence-two induction step, conditional only on the flip-length
comparison. -/
theorem olerFunctional_deleteLongestEdge_of_two_incident_of_minimality
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hcard : (K.incidentTriangles e).card = 2)
    (hlen : ∀ f ∈ K.edges, 1 ≤ edgeLength (x := x) f)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e)
    (hmin : ∀ M : PlanarSimplicialComplex x,
      M.vertexIndices = K.vertexIndices → M.realization = K.realization →
      M.edges.card = K.edges.card → M.area = K.area →
      M.perimeter = K.perimeter → M.eulerCharacteristic = K.eulerCharacteristic →
      K.edgeLengthSum ≤ M.edgeLengthSum) :
    ∃ a b c d,
      ∃ (htri₁ : ({a, b, c} : Finset (Fin n)) ∈ K.triangles),
      ∃ (htri₂ : ({a, b, d} : Finset (Fin n)) ∈ K.triangles),
      ∃ (hinc : K.incidentTriangles e =
        {({a, b, c} : Finset (Fin n)), {a, b, d}}),
        e = {a, b} ∧
          (K.deleteInteriorEdgePair e {a, b, c} {a, b, d} he htri₁ htri₂ hinc).olerFunctional ≤
            K.olerFunctional := by
  obtain ⟨a, b, c, d, heq, htri₁, htri₂, hab, hac, hbc, had, hbd, hcd,
      horient₁, horient₂, hSC, hnotedge, hnotface, hlocalGeom⟩ :=
    K.twoIncidentTriangles_localEstimate_of_minimality e he hcard hlen hmax hmin
  let t : Finset (Fin n) := {a, b, c}
  let u : Finset (Fin n) := {a, b, d}
  have htriNe : t ≠ u := by
    intro htu
    have hc : c ∈ t := by simp [t]
    rw [htu] at hc
    simp only [u, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hca | hcb | hcd'
    · exact hac hca.symm
    · exact hbc hcb.symm
    · exact hcd hcd'
  have hmemT : t ∈ K.incidentTriangles e := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simpa [t] using htri₁
    · rw [heq]
      simp [t]
  have hmemU : u ∈ K.incidentTriangles e := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simpa [u] using htri₂
    · rw [heq]
      simp [u]
  have hpairSubset : ({t, u} : Finset (Finset (Fin n))) ⊆ K.incidentTriangles e := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact hmemT
    · exact hmemU
  have hinc : K.incidentTriangles e = {t, u} := by
    have hpairEq : ({t, u} : Finset (Finset (Fin n))) = K.incidentTriangles e :=
      Finset.eq_of_subset_of_card_le hpairSubset (by simp [hcard, htriNe])
    exact hpairEq.symm
  have hcor := K.perimeterCorrection_twoTriangles_eq_outerSides
    e t u he (by simpa [t] using htri₁) (by simpa [u] using htri₂)
    a b c d heq rfl rfl hab hac hbc had hbd
  have hvolT : (volume (simplexHull x t)).toReal =
      orient (x a) (x b) (x c) / 2 := by
    change (volume (simplexHull x ({a, b, c} : Finset (Fin n)))).toReal = _
    rw [volume_simplexHull_triple (x := x) a b c]
    rw [ENNReal.toReal_ofReal (by positivity), abs_of_pos horient₂]
  have habdneg : orient (x a) (x b) (x d) < 0 := by
    rw [orient_swap₂₃] at horient₁
    linarith
  have hvolU : (volume (simplexHull x u)).toReal =
      orient (x a) (x d) (x b) / 2 := by
    change (volume (simplexHull x ({a, b, d} : Finset (Fin n)))).toReal = _
    rw [volume_simplexHull_triple (x := x) a b d]
    rw [ENNReal.toReal_ofReal (by positivity), abs_of_neg habdneg]
    rw [← orient_swap₂₃]
  have hareaSum : (volume (simplexHull x t)).toReal +
      (volume (simplexHull x u)).toReal =
        (orient (x a) (x d) (x b) + orient (x a) (x b) (x c)) / 2 := by
    rw [hvolT, hvolU]
    ring
  have hlocal :
      4 / Real.sqrt 3 *
          ((volume (simplexHull x t)).toReal +
            (volume (simplexHull x u)).toReal) + 2 ≥
        ∑ f ∈ K.edges.erase e,
          ((if f ⊆ t then edgeLength (x := x) f else 0) +
            (if f ⊆ u then edgeLength (x := x) f else 0)) := by
    calc
      _ = 4 / Real.sqrt 3 *
            ((orient (x a) (x d) (x b) + orient (x a) (x b) (x c)) / 2) + 2 := by
              rw [hareaSum]
      _ ≥ dist (x a) (x d) + dist (x d) (x b) +
            dist (x b) (x c) + dist (x c) (x a) := hlocalGeom
      _ = _ := hcor.symm
  have hfunctional := K.olerFunctional_deleteInteriorEdgePair_of_local
    e t u he (by simpa [t] using htri₁) (by simpa [u] using htri₂) htriNe hinc hlocal
  refine ⟨a, b, c, d, (by simpa [t] using htri₁), (by simpa [u] using htri₂),
    ?_, heq, ?_⟩
  · simpa [t, u] using hinc
  · simpa [t, u] using hfunctional


/-- Folkman--Graham's global inequality for a finite planar simplicial complex
whose distinct indexed points are separated by at least one. The proof uses
strong induction on the edge count and minimizes edge length among complexes
preserving the six invariants needed by the flip. -/
theorem oler_global_bound (K : PlanarSimplicialComplex x)
    (hsep : ∀ i ∈ K.vertexIndices, ∀ j ∈ K.vertexIndices,
      i ≠ j → 1 ≤ dist (x i) (x j)) :
    (K.vertices.card : ℝ) ≤ K.olerFunctional := by
  classical
  suffices hstrong : ∀ m : ℕ, ∀ L : PlanarSimplicialComplex x,
      L.edges.card = m →
      (∀ i ∈ L.vertexIndices, ∀ j ∈ L.vertexIndices,
        i ≠ j → 1 ≤ dist (x i) (x j)) →
      (L.vertices.card : ℝ) ≤ L.olerFunctional by
    exact hstrong K.edges.card K rfl hsep
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro L hm hsepL
    by_cases hm0 : m = 0
    · subst m
      have hedges : L.edges = ∅ := Finset.card_eq_zero.mp hm0
      have htriangles : L.triangles = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have htc : t.card = 3 := (Finset.mem_filter.mp ht).2
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
          Finset.two_lt_card.mp (by omega : 2 < t.card)
        have hsub : ({a, b} : Finset (Fin n)) ⊆ t := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact ha
          · exact hb
        have hedge := L.edge_face_of_triangle ht hsub (by simp [hab])
        simp [hedges] at hedge
      simp [olerFunctional, PlanarSimplicialComplex.area,
        PlanarSimplicialComplex.perimeter, eulerCharacteristic, hedges, htriangles]
    · have hmpos : 0 < m := by omega
      obtain ⟨M, hidx, hreal, hedgeCount, harea, hperim, heuler, hmin⟩ :=
        L.exists_min_edgeLengthSum_with_invariants
      have hminM : ∀ N : PlanarSimplicialComplex x,
          N.vertexIndices = M.vertexIndices → N.realization = M.realization →
          N.edges.card = M.edges.card → N.area = M.area →
          N.perimeter = M.perimeter → N.eulerCharacteristic = M.eulerCharacteristic →
          M.edgeLengthSum ≤ N.edgeLengthSum := by
        intro N hNidx hNreal hNedges hNarea hNperim hNeuler
        apply hmin N
        · exact hNidx.trans hidx
        · exact hNreal.trans hreal
        · exact hNedges.trans hedgeCount
        · exact hNarea.trans harea
        · exact hNperim.trans hperim
        · exact hNeuler.trans heuler
      have hsepM : ∀ i ∈ M.vertexIndices, ∀ j ∈ M.vertexIndices,
          i ≠ j → 1 ≤ dist (x i) (x j) := by
        intro i hi j hj hij
        apply hsepL i _ j _ hij
        · rw [← hidx]
          exact hi
        · rw [← hidx]
          exact hj
      have hlenM : ∀ f ∈ M.edges, 1 ≤ edgeLength (x := x) f := by
        intro f hf
        obtain ⟨a, b, hab, rfl, hdist⟩ :=
          edgeLength_eq_dist (x := x) (Finset.mem_filter.mp hf).2
        rw [hdist]
        have ha : a ∈ M.vertexIndices := M.mem_vertexIndices_of_mem_face
          (Finset.mem_filter.mp hf).1 (by simp)
        have hb : b ∈ M.vertexIndices := M.mem_vertexIndices_of_mem_face
          (Finset.mem_filter.mp hf).1 (by simp)
        exact hsepM a ha b hb hab
      have hMcard : M.edges.card = m := by rw [hedgeCount, hm]
      have hMnonempty : M.edges.Nonempty := by
        apply Finset.card_pos.mp
        rw [hMcard]
        exact hmpos
      obtain ⟨e, he, hmax⟩ := M.exists_longest_edge hMnonempty
      have hincBound := M.incidentTriangles_card_le_two
        (M.card_eq_two_of_mem_edges he)
      have hincCases : (M.incidentTriangles e).card = 0 ∨
          (M.incidentTriangles e).card = 1 ∨ (M.incidentTriangles e).card = 2 := by
        omega
      have hMbound : (M.vertices.card : ℝ) ≤ M.olerFunctional := by
        rcases hincCases with hzero | hboundary | hinterior
        · obtain ⟨hfree, hfunc⟩ := M.olerFunctional_deleteLongestEdge_of_zero_incidence
            e he hzero (hlenM e he)
          let D := M.deleteIsolatedEdge e he hfree
          have hvertices : D.vertices = M.vertices := by
            have hecard : e.card = 2 := M.card_eq_two_of_mem_edges he
            ext v
            simp only [D, PlanarSimplicialComplex.vertices,
              PlanarSimplicialComplex.deleteIsolatedEdge,
              Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hne, hmem⟩, hcard⟩
              exact ⟨hmem, hcard⟩
            · rintro ⟨hmem, hcard⟩
              refine ⟨⟨?_, hmem⟩, hcard⟩
              intro hve
              have := congrArg Finset.card hve
              omega
          have hedgesD : D.edges = M.edges.erase e := by
            ext f
            simp only [D, PlanarSimplicialComplex.edges,
              PlanarSimplicialComplex.deleteIsolatedEdge,
              Finset.mem_filter, Finset.mem_erase, and_assoc]
          have hDsmall : D.edges.card < m := by
            rw [hedgesD, Finset.card_erase_of_mem he, hMcard]
            omega
          have hidxD : D.vertexIndices = M.vertexIndices := by
            simp only [PlanarSimplicialComplex.vertexIndices_eq_biUnion_vertices,
              hvertices]
          have hsepD : ∀ i ∈ D.vertexIndices, ∀ j ∈ D.vertexIndices,
              i ≠ j → 1 ≤ dist (x i) (x j) := by
            intro i hi j hj hij
            have hiM : i ∈ M.vertexIndices := by rw [← hidxD]; exact hi
            have hjM : j ∈ M.vertexIndices := by rw [← hidxD]; exact hj
            exact hsepM i hiM j hjM hij
          have hDind := ih D.edges.card hDsmall D rfl hsepD
          calc
            (M.vertices.card : ℝ) = (D.vertices.card : ℝ) := by rw [hvertices]
            _ ≤ D.olerFunctional := hDind
            _ ≤ M.olerFunctional := hfunc
        · obtain ⟨t, hinc⟩ := Finset.card_eq_one.mp hboundary
          have ht : t ∈ M.triangles := by
            have ht' : t ∈ M.incidentTriangles e := by rw [hinc]; simp
            exact (Finset.mem_filter.mp ht').1
          have hinc' : M.incidentTriangles e = {t} := hinc
          have hfunc := M.olerFunctional_deleteBoundaryTriangle_of_longestEdge
            e t he ht hinc' hlenM hmax
          let D := M.deleteBoundaryTriangle e t he ht hinc'
          have hvertices : D.vertices = M.vertices := by
            have hecard : e.card = 2 := M.card_eq_two_of_mem_edges he
            have htcard : t.card = 3 := (Finset.mem_filter.mp ht).2
            ext v
            simp only [D, PlanarSimplicialComplex.vertices,
              PlanarSimplicialComplex.deleteBoundaryTriangle,
              Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hneT, hneE, hmem⟩, hcard⟩
              exact ⟨hmem, hcard⟩
            · rintro ⟨hmem, hcard⟩
              refine ⟨⟨?_, ?_, hmem⟩, hcard⟩
              · intro hvT
                have := congrArg Finset.card hvT
                omega
              · intro hvE
                have := congrArg Finset.card hvE
                omega
          have hedgesD : D.edges = M.edges.erase e := by
            ext f
            have hecard : e.card = 2 := M.card_eq_two_of_mem_edges he
            have htcard : t.card = 3 := (Finset.mem_filter.mp ht).2
            simp only [D, PlanarSimplicialComplex.edges,
              PlanarSimplicialComplex.deleteBoundaryTriangle,
              Finset.mem_filter, Finset.mem_erase]
            simp only [and_assoc]
            constructor
            · rintro ⟨_, hneE, hmem, hcard⟩
              exact ⟨hneE, hmem, hcard⟩
            · rintro ⟨hneE, hmem, hcard⟩
              exact ⟨by
                intro hft
                have := congrArg Finset.card hft
                omega, hneE, hmem, hcard⟩
          have hDsmall : D.edges.card < m := by
            rw [hedgesD, Finset.card_erase_of_mem he, hMcard]
            omega
          have hidxD : D.vertexIndices = M.vertexIndices := by
            simp only [PlanarSimplicialComplex.vertexIndices_eq_biUnion_vertices,
              hvertices]
          have hsepD : ∀ i ∈ D.vertexIndices, ∀ j ∈ D.vertexIndices,
              i ≠ j → 1 ≤ dist (x i) (x j) := by
            intro i hi j hj hij
            have hiM : i ∈ M.vertexIndices := by rw [← hidxD]; exact hi
            have hjM : j ∈ M.vertexIndices := by rw [← hidxD]; exact hj
            exact hsepM i hiM j hjM hij
          have hDind := ih D.edges.card hDsmall D rfl hsepD
          calc
            (M.vertices.card : ℝ) = (D.vertices.card : ℝ) := by rw [hvertices]
            _ ≤ D.olerFunctional := hDind
            _ ≤ M.olerFunctional := hfunc
        · obtain ⟨a, b, c, d, ht, hu, hinc, heq, hfunc⟩ :=
            M.olerFunctional_deleteLongestEdge_of_two_incident_of_minimality
              e he hinterior hlenM hmax hminM
          let D := M.deleteInteriorEdgePair e {a, b, c} {a, b, d} he ht hu hinc
          obtain ⟨hvertices, hedgesD, _⟩ :=
            M.faces_deleteInteriorEdgePair e {a, b, c} {a, b, d} he ht hu hinc
          have hDsmall : D.edges.card < m := by
            rw [hedgesD, Finset.card_erase_of_mem he, hMcard]
            omega
          have hidxD : D.vertexIndices = M.vertexIndices := by
            simp only [D, PlanarSimplicialComplex.vertexIndices_eq_biUnion_vertices,
              hvertices]
          have hsepD : ∀ i ∈ D.vertexIndices, ∀ j ∈ D.vertexIndices,
              i ≠ j → 1 ≤ dist (x i) (x j) := by
            intro i hi j hj hij
            have hiM : i ∈ M.vertexIndices := by rw [← hidxD]; exact hi
            have hjM : j ∈ M.vertexIndices := by rw [← hidxD]; exact hj
            exact hsepM i hiM j hjM hij
          have hDind := ih D.edges.card hDsmall D rfl hsepD
          calc
            (M.vertices.card : ℝ) = (D.vertices.card : ℝ) := by rw [hvertices]
            _ ≤ D.olerFunctional := hDind
            _ ≤ M.olerFunctional := hfunc
      have hvertsLM : L.vertices = M.vertices :=
        vertices_eq_of_vertexIndices_eq (K := L) M hidx.symm
      have hfuncLM : L.olerFunctional = M.olerFunctional := by
        simp [olerFunctional, harea, hperim, heuler]
      rw [hvertsLM, hfuncLM]
      exact hMbound


/-- Applying the global Oler inequality to the face-to-face triangulation of a
finite general-position point set gives the corresponding complex-functional
bound for its full cardinality and convex-hull area. The perimeter and Euler
terms remain explicit in the resulting complex. -/
theorem exists_generalPosition_oler_complex_bound
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) :
    ∃ K : PlanarSimplicialComplex x,
      K.vertexIndices = Finset.univ ∧
      K.realization = convexHull ℝ (Set.range x) ∧
      K.area = volume (convexHull ℝ (Set.range x)) ∧
      K.perimeter =
        ∑ e ∈ K.edges.filter (fun e => (K.incidentTriangles e).card = 1),
          edgeLength (x := x) e ∧
      K.eulerCharacteristic = 1 ∧
      (n : ℝ) ≤ (2 / Real.sqrt 3) *
        (volume (convexHull ℝ (Set.range x))).toReal +
          K.perimeter / 2 + 1 := by
  obtain ⟨K, hvertices, hrealization, harea, hperimeter, hpositive,
      htriangles, hincidence⟩ :=
    exists_planarComplex_of_generalPositionTriangulation x hn hx
  obtain ⟨_, _, _, hboundary, _⟩ :=
    K.perimeter_eq_hullChain_sideLengthSum hn hx hrealization hpositive
  have hvertexCard : K.vertices.card = n := by
    rw [card_vertices_eq_vertexIndices_card, hvertices]
    simp
  have heuler := K.eulerCharacteristic_eq_one_of_triangulation_counts
    hvertexCard htriangles hincidence hboundary
  refine ⟨K, hvertices, hrealization, harea, hperimeter, heuler, ?_⟩
  have hsepK : ∀ i ∈ K.vertexIndices, ∀ j ∈ K.vertexIndices,
      i ≠ j → 1 ≤ dist (x i) (x j) := by
    intro i _ j _ hij
    exact hsep i j hij
  have hbound := PlanarSimplicialComplex.oler_global_bound K hsepK
  rw [hvertexCard] at hbound
  simpa [PlanarSimplicialComplex.olerFunctional, harea, heuler] using hbound

/-- The global complex inequality specialized to a general-position finite
configuration, with the boundary term written explicitly as the length of its
cyclic convex-hull sides. -/
theorem generalPosition_oler_bound_by_hull_sides
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) :
    ∃ σ : Fin (hullCount x) → Fin n, Function.Injective σ ∧
      (n : ℝ) ≤ (2 / Real.sqrt 3) *
        (volume (convexHull ℝ (Set.range x))).toReal +
          (∑ i : Fin (hullCount x),
            edgeLength (x := x) {σ i,
              σ ((⟨hullCount x, fun j => x (σ j)⟩ : RawPolygon).next i)}) / 2 + 1 := by
  obtain ⟨K, hvertices, hrealization, harea, σ, hσ, hperimeter, heuler⟩ :=
    exists_generalPosition_hullComplex_boundaryData x hn hx
  have hvertexCard : K.vertices.card = n := by
    rw [card_vertices_eq_vertexIndices_card, hvertices]
    simp
  have hsepK : ∀ i ∈ K.vertexIndices, ∀ j ∈ K.vertexIndices,
      i ≠ j → 1 ≤ dist (x i) (x j) := by
    intro i _ j _ hij
    exact hsep i j hij
  have hglobal := K.oler_global_bound hsepK
  rw [hvertexCard] at hglobal
  have hbound : (n : ℝ) ≤ (2 / Real.sqrt 3) *
      (volume (convexHull ℝ (Set.range x))).toReal + K.perimeter / 2 + 1 := by
    simpa [PlanarSimplicialComplex.olerFunctional, harea, heuler] using hglobal
  exact ⟨σ, hσ, by rw [hperimeter] at hbound; exact hbound⟩


/-- Oler's estimate for a general-position separated point set in a disk,
with the hull perimeter term replaced by the containing disk circumference. -/
theorem generalPosition_oler_bound_in_disk
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {ρ : ℝ} (hpoints : ∀ i, ‖x i‖ ≤ ρ) :
    (n : ℝ) ≤ (2 / Real.sqrt 3) *
      (volume (convexHull ℝ (Set.range x))).toReal + Real.pi * ρ + 1 := by
  obtain ⟨K, hvertices, hreal, harea, _, hpositive,
      htriangles, hincidence⟩ :=
    exists_planarComplex_of_generalPositionTriangulation x hn hx
  obtain ⟨_, _, _, hboundary, _⟩ :=
    K.perimeter_eq_hullChain_sideLengthSum hn hx hreal hpositive
  have hvertexCard : K.vertices.card = n := by
    rw [card_vertices_eq_vertexIndices_card, hvertices]
    simp
  have heuler := K.eulerCharacteristic_eq_one_of_triangulation_counts
    hvertexCard htriangles hincidence hboundary
  have hsepK : ∀ i ∈ K.vertexIndices, ∀ j ∈ K.vertexIndices,
      i ≠ j → 1 ≤ dist (x i) (x j) := by
    intro i _ j _ hij
    exact hsep i j hij
  have hglobal := K.oler_global_bound hsepK
  rw [hvertexCard] at hglobal
  have hglobal' : (n : ℝ) ≤ (2 / Real.sqrt 3) *
      (volume (convexHull ℝ (Set.range x))).toReal + K.perimeter / 2 + 1 := by
    simpa [PlanarSimplicialComplex.olerFunctional, harea, heuler] using hglobal
  have hperimeter := K.perimeter_le_two_pi_mul_radius_of_hull_in_disk
    hn hx hreal hpositive hpoints
  have hhalf : K.perimeter / 2 ≤ Real.pi * ρ := by nlinarith [hperimeter]
  linarith [hglobal', hhalf]

/-- The general-position Oler bound specialized to a disk using its area.
This yields the classical quadratic term and linear boundary correction. -/
theorem generalPosition_oler_area_bound_in_disk
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n) (hx : NoThreeCollinear x)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {ρ : ℝ} (hpoints : ∀ i, ‖x i‖ ≤ ρ) :
    (n : ℝ) ≤ (2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) +
      Real.pi * ρ + 1 := by
  have hρ : 0 ≤ ρ := by
    have hzero := hpoints ⟨0, by omega⟩
    exact le_trans (norm_nonneg _) hzero
  have harea := convexHull_volume_le_disk hρ hpoints
  have hcoeff : 0 ≤ 2 / Real.sqrt 3 := by positivity
  have harea' := mul_le_mul_of_nonneg_left harea hcoeff
  have hbound := generalPosition_oler_bound_in_disk x hn hx hsep hpoints
  linarith [harea']

/-- Oler's disk estimate for an arbitrary finite separated configuration.
The no-three-collinear hypothesis is removed by first expanding the
configuration slightly, perturbing it into general position, and then taking
the limit as the expansion tends to zero. -/
theorem oler_bound_in_disk_of_three_le
    {n : ℕ} (x : Fin n → Point2D) (hn : 3 ≤ n)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {ρ : ℝ} (hpoints : ∀ i, ‖x i‖ ≤ ρ) :
    (n : ℝ) ≤ (2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) + Real.pi * ρ + 1 := by
  let ε : ℕ → ℝ := fun k => 1 / (k + 1)
  let expanded (k : ℕ) (i : Fin n) : Point2D := (1 + 2 * ε k) • x i
  let radius (k : ℕ) : ℝ := (1 + 2 * ε k) * ρ + ε k
  have hε (k : ℕ) : 0 < ε k := by
    dsimp [ε]
    positivity
  have hgen (k : ℕ) : ∃ y : Fin n → Point2D,
      Function.Injective y ∧ NoThreeCollinear y ∧
        (∀ i j, i ≠ j → 1 ≤ dist (y i) (y j)) ∧
        (∀ i, ‖y i‖ ≤ radius k) := by
    obtain ⟨y, hyinj, hygp, hyclose⟩ :=
      exists_close_generalPosition_configuration (expanded k) (hε k)
    refine ⟨y, hyinj, hygp, ?_, ?_⟩
    · intro i j hij
      have hscale : dist (expanded k i) (expanded k j) =
          (1 + 2 * ε k) * dist (x i) (x j) := by
        simp [expanded, dist_smul₀, abs_of_pos (by positivity : 0 < 1 + 2 * ε k)]
      have htriangle := dist_triangle (expanded k i) (y i) (expanded k j)
      have htriangle' := dist_triangle (y i) (y j) (expanded k j)
      have hci := hyclose i
      have hcj := hyclose j
      rw [dist_comm (y j) (expanded k j)] at htriangle'
      rw [hscale] at htriangle
      have hdist : (1 + 2 * ε k) ≤ dist (expanded k i) (expanded k j) := by
        rw [hscale]
        have hcoef : 0 ≤ (1 + 2 * ε k) := by positivity
        simpa using mul_le_mul_of_nonneg_left (hsep i j hij) hcoef
      calc
        1 ≤ (1 + 2 * ε k) - 2 * ε k := by
          have heq : (1 + 2 * ε k) - 2 * ε k = 1 := by ring
          rw [heq]
        _ ≤ dist (expanded k i) (expanded k j) -
            dist (expanded k i) (y i) - dist (expanded k j) (y j) := by
          nlinarith [hci, hcj, hdist]
        _ ≤ dist (y i) (y j) := by
          nlinarith [htriangle, htriangle']
    · intro i
      have hnormdiff : ‖y i - expanded k i‖ = dist (expanded k i) (y i) := by
        rw [dist_eq_norm, norm_sub_rev]
      have hnorm : ‖expanded k i‖ = (1 + 2 * ε k) * ‖x i‖ := by
        simp [expanded, norm_smul, abs_of_pos (by positivity : 0 < 1 + 2 * ε k)]
      calc
        ‖y i‖ = ‖expanded k i + (y i - expanded k i)‖ := by congr 1; abel
        _ ≤ ‖expanded k i‖ + ‖y i - expanded k i‖ := norm_add_le _ _
        _ ≤ (1 + 2 * ε k) * ρ + ε k := by
          rw [hnorm, hnormdiff]
          have := hyclose i
          have hcoef : 0 ≤ 1 + 2 * ε k := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (hpoints i) hcoef]
  have hbound (k : ℕ) : (n : ℝ) ≤
      (2 / Real.sqrt 3) * (Real.pi * (radius k) ^ 2) +
        Real.pi * radius k + 1 := by
    obtain ⟨y, _, hygp, hysep, hypts⟩ := hgen k
    exact generalPosition_oler_area_bound_in_disk y hn hygp hysep hypts
  have hεlim : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    change Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) Filter.atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hrlim : Filter.Tendsto radius Filter.atTop (𝓝 ρ) := by
    have hcont : ContinuousAt (fun t : ℝ => (1 + 2 * t) * ρ + t) 0 := by
      fun_prop
    change Filter.Tendsto ((fun t : ℝ => (1 + 2 * t) * ρ + t) ∘ ε)
      Filter.atTop (𝓝 ρ)
    simpa using hcont.tendsto.comp hεlim
  have hboundlim : Filter.Tendsto
      (fun k : ℕ => (2 / Real.sqrt 3) * (Real.pi * (radius k) ^ 2) +
        Real.pi * radius k + 1) Filter.atTop
      (𝓝 ((2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) + Real.pi * ρ + 1)) := by
    have hcont : ContinuousAt
        (fun r : ℝ => (2 / Real.sqrt 3) * (Real.pi * r ^ 2) + Real.pi * r + 1) ρ := by
      fun_prop
    change Filter.Tendsto
      ((fun r : ℝ => (2 / Real.sqrt 3) * (Real.pi * r ^ 2) + Real.pi * r + 1) ∘ radius)
      Filter.atTop (𝓝 ((2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) + Real.pi * ρ + 1))
    exact hcont.tendsto.comp hrlim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hboundlim hbound

/-- Oler's disk estimate holds for every finite cardinality, including the
empty, singleton, and two-point cases. -/
theorem oler_bound_in_disk
    {n : ℕ} (x : Fin n → Point2D)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hpoints : ∀ i, ‖x i‖ ≤ ρ) :
    (n : ℝ) ≤ (2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) + Real.pi * ρ + 1 := by
  by_cases hn : 3 ≤ n
  · exact oler_bound_in_disk_of_three_le x hn hsep hpoints
  · have hsmall : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hsmall with rfl | rfl | rfl
    · norm_num
      positivity
    · have hquad : 0 ≤ (2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) := by positivity
      have hlin : 0 ≤ Real.pi * ρ := mul_nonneg Real.pi_pos.le hρ
      norm_num
      linarith
    · let i₀ : Fin 2 := ⟨0, by omega⟩
      let i₁ : Fin 2 := ⟨1, by omega⟩
      have hdist : 1 ≤ dist (x i₀) (x i₁) := hsep i₀ i₁ (by decide)
      have hupper : dist (x i₀) (x i₁) ≤ ‖x i₀‖ + ‖x i₁‖ := by
        simpa using dist_triangle (x i₀) (0 : Point2D) (x i₁)
      have hρhalf : (1 : ℝ) / 2 ≤ ρ := by
        rw [show (1 : ℝ) = (1 / 2) * 2 by norm_num]
        nlinarith [hpoints i₀, hpoints i₁]
      have hlinear : (3 : ℝ) / 2 < Real.pi * ρ := by
        have hmul := mul_le_mul_of_nonneg_left hρhalf Real.pi_pos.le
        nlinarith [Real.pi_gt_three]
      have hquad : 0 ≤ (2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) := by positivity
      have htotal : 2 < (2 / Real.sqrt 3) * (Real.pi * ρ ^ 2) +
          Real.pi * ρ + 1 := by linarith
      norm_num
      linarith

/-- Oler's inequality for centers of unit disks in an arbitrary disk
container. The centers need only be pairwise separated by at least two; no
general-position assumption is required. -/
theorem oler_unit_circle_packing_bound
    {n : ℕ} (x : Fin n → Point2D)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j))
    {R : ℝ} (hR : 1 ≤ R) (hcenters : ∀ i, ‖x i‖ ≤ R - 1) :
    (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) +
      Real.pi * (R - 1) / 2 + 1 := by
  let y : Fin n → Point2D := fun i => (1 / 2 : ℝ) • x i
  have hysep : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j) := by
    intro i j hij
    have hdist : dist (y i) (y j) = (1 / 2 : ℝ) * dist (x i) (x j) := by
      simp [y, dist_smul₀]
    rw [hdist]
    nlinarith [hsep i j hij]
  have hypts : ∀ i, ‖y i‖ ≤ (R - 1) / 2 := by
    intro i
    have hnorm : ‖y i‖ = (1 / 2 : ℝ) * ‖x i‖ := by
      simp [y, norm_smul]
    rw [hnorm]
    nlinarith [hcenters i]
  have hρ : 0 ≤ (R - 1) / 2 := by linarith
  have hbound := oler_bound_in_disk y hysep hρ hypts
  have hquad : (2 / Real.sqrt 3) *
      (Real.pi * ((R - 1) / 2) ^ 2) =
        Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) := by ring
  rw [hquad] at hbound
  have hlinear : Real.pi * ((R - 1) / 2) = Real.pi * (R - 1) / 2 := by ring
  rw [hlinear] at hbound
  exact hbound

/-- The rational Oler thresholds give strict container-radius lower bounds
for every packing size from 22 through 36. -/
theorem oler_unit_circle_packing_radius_gt_rational_threshold
    {n : ℕ} {R : ℝ} (hn₁ : 22 ≤ n) (hn₂ : n ≤ 36)
    (hR : 1 ≤ R) (x : Fin n → Point2D)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j))
    (hcenters : ∀ i, ‖x i‖ ≤ R - 1) :
    1 + (olerRationalCenterThreshold n : ℝ) < R := by
  have hbound := oler_unit_circle_packing_bound x hsep hR hcenters
  exact oler_unit_disk_container_radius_gt_rational_threshold hn₁ hn₂ hR hbound



end PlanarSimplicialComplex

end ComputationalGeometry
