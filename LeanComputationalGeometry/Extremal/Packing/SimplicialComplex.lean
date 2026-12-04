import LeanComputationalGeometry.Extremal.Area
import LeanComputationalGeometry.Extremal.TriangulationFaces

/-!
# Finite planar simplicial complexes

This is a finite-face representation for planar simplicial complexes on a
fixed finite point configuration. Unlike polygon triangulation certificates,
it represents arbitrary subcomplexes: isolated vertices and edges, holes, and
disconnected realizations are permitted.
-/

namespace ComputationalGeometry

open Set MeasureTheory

/-- A linear functional has proportional values and signed areas when its
kernel contains the direction of a fixed edge. -/
theorem orient_mul_map_sub_eq_of_map_eq
    (f : Point2D →L[ℝ] ℝ) {a b c d : Point2D} (hab : f a = f b) :
    orient a b c * (f d - f a) = orient a b d * (f c - f a) := by
  let u := b - a
  let v := c - a
  let w := d - a
  let α := f (Point2D.mk 1 0)
  let β := f (Point2D.mk 0 1)
  have hcoord (p : Point2D) : f p = α * p.x + β * p.y := by
    have hp : p = p.x • Point2D.mk 1 0 + p.y • Point2D.mk 0 1 := by
      apply Point2D.ext <;> simp
    rw [hp]
    simp [α, β, mul_comm]
  have hu : α * u.x + β * u.y = 0 := by
    have hu' : f u = 0 := by
      dsimp [u]
      rw [map_sub, hab]
      ring
    rw [← hcoord u]
    exact hu'
  have hpoly : cross u v * (α * w.x + β * w.y) -
      cross u w * (α * v.x + β * v.y) =
      -(α * u.x + β * u.y) * cross v w := by
    simp only [cross]
    ring
  have hdet : cross u v * f w = cross u w * f v := by
    rw [hcoord w, hcoord v]
    have := hpoly
    have hzero : cross u v * (α * w.x + β * w.y) -
        cross u w * (α * v.x + β * v.y) = 0 := by simpa [hu] using this
    linarith
  simpa [u, v, w, orient_def, cross, map_sub] using hdet

/-- The geometric realization of a finite vertex-index set as its convex
hull. -/
def simplexHull {n : ℕ} (x : Fin n → Point2D) (s : Finset (Fin n)) : Set Point2D :=
  convexHull ℝ (x '' (s : Set (Fin n)))

/-- A finite planar simplicial complex is a finite family of nonempty vertex
sets of size at most three, closed under nonempty subsets, whose geometric
simplexes intersect exactly in their common face. The injectivity condition
ensures that the indices really denote distinct geometric vertices. -/
structure PlanarSimplicialComplex {n : ℕ} (x : Fin n → Point2D) where
  faces : Finset (Finset (Fin n))
  vertices_injective : Function.Injective x
  face_nonempty : ∀ ⦃s⦄, s ∈ faces → s.Nonempty
  face_card_le_three : ∀ ⦃s⦄, s ∈ faces → s.card ≤ 3
  face_affineIndependent : ∀ ⦃s⦄, s ∈ faces →
    AffineIndependent ℝ (fun i : {i // i ∈ s} => x i)
  face_closed : ∀ ⦃s t⦄, s ∈ faces → t ⊆ s → t.Nonempty → t ∈ faces
  geometric_intersection : ∀ ⦃s t⦄, s ∈ faces → t ∈ faces →
    simplexHull x s ∩ simplexHull x t = simplexHull x (s ∩ t)

/-- For a fixed finite indexed point configuration, there are only finitely
many planar simplicial complexes: the face set determines all proof fields. -/
theorem finite_planarSimplicialComplex {n : ℕ} (x : Fin n → Point2D) :
    Finite (PlanarSimplicialComplex x) := by
  classical
  apply Finite.of_injective (fun K : PlanarSimplicialComplex x => K.faces)
  intro A B h
  cases A with
  | mk A_faces A_injective A_nonempty A_card A_independent A_closed A_intersection =>
    cases B with
    | mk B_faces B_injective B_nonempty B_card B_independent B_closed B_intersection =>
      simp_all

/-- If two closed triangles meet only along the side `a-b`, then their
interiors are disjoint. The proof uses the strict orientation test for the
interior of the first triangle and the fact that every point of the shared
segment has zero orientation against that side. -/
theorem disjoint_triangle_interiors_of_inter_eq_edge
    {a b c d : Point2D} (habc : 0 < orient a b c)
    (hinter : convexHull ℝ ({a, b, c} : Set Point2D) ∩
      convexHull ℝ ({a, b, d} : Set Point2D) = convexHull ℝ {a, b}) :
    Disjoint (interior (convexHull ℝ ({a, b, c} : Set Point2D)))
      (interior (convexHull ℝ ({a, b, d} : Set Point2D))) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hp₁' : p ∈ convexHull ℝ ({a, b, c} : Set Point2D) := interior_subset hp₁
  have hp₂' : p ∈ convexHull ℝ ({a, b, d} : Set Point2D) := interior_subset hp₂
  have hshared : p ∈ convexHull ℝ ({a, b} : Set Point2D) := by
    rw [← hinter]
    exact ⟨hp₁', hp₂'⟩
  have hzero : orient a b p = 0 := by
    apply Segment.orient_eq_zero_of_mem (s := ⟨a, b⟩)
    simpa [Segment.toSet, convexHull_pair] using hshared
  have hstrict : 0 < orient a b p := by
    have hi : p ∈ interior (Triangle.toSet ⟨a, b, c⟩) := by
      simpa [Triangle.toSet] using hp₁
    exact ((Triangle.mem_interior_toSet_iff
      (T := ⟨a, b, c⟩) (by simpa [Triangle.IsCCW, Triangle.signedArea2] using habc) p).mp hi).1
  linarith

/-- A finite set of nonzero real side labels with pairwise negative products
has at most two elements. This is the combinatorial step used for planar edge
incidence once opposite-side geometry has been established. -/
theorem card_le_two_of_pairwise_negative_products
    {α : Type*} [DecidableEq α] (s : Finset α) (side : α → ℝ)
    (hnz : ∀ a ∈ s, side a ≠ 0)
    (hopp : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → side a * side b < 0) :
    s.card ≤ 2 := by
  by_contra hcard
  have hthree : 2 < s.card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    (Finset.two_lt_card (s := s)).mp hthree
  rcases lt_trichotomy 0 (side a) with hapos | hzero | haneg
  · have hba := hopp a ha b hb hab
    have hca := hopp a ha c hc hac
    have hbneg : side b < 0 := by nlinarith [hnz b hb]
    have hcneg : side c < 0 := by nlinarith [hnz c hc]
    have hbc' := hopp b hb c hc hbc
    nlinarith
  · exact (hnz a ha) hzero.symm
  · have hba := hopp a ha b hb hab
    have hca := hopp a ha c hc hac
    have hbpos : 0 < side b := by nlinarith [hnz b hb]
    have hcpos : 0 < side c := by nlinarith [hnz c hc]
    have hbc' := hopp b hb c hc hbc
    nlinarith

/-- A subset of four distinct vertices which contains neither of two
opposite pairs has at most two of those vertices. This is the combinatorial
restriction on a retained face after deleting one diagonal and ruling out the
other. -/
theorem card_inter_four_le_two_of_not_opposite_pairs
    {α : Type*} [DecidableEq α] (s : Finset α) (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnotab : ¬ ({a, b} : Finset α) ⊆ s)
    (hnotcd : ¬ ({c, d} : Finset α) ⊆ s) :
    (s ∩ {a, b, c, d}).card ≤ 2 := by
  classical
  by_contra h
  have hthree : 2 < (s ∩ {a, b, c, d}).card := by omega
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :=
    Finset.two_lt_card.mp hthree
  have hi' := Finset.mem_inter.mp hi
  have hj' := Finset.mem_inter.mp hj
  have hk' := Finset.mem_inter.mp hk
  have hqi : i = a ∨ i = b ∨ i = c ∨ i = d := by simpa using hi'.2
  have hqj : j = a ∨ j = b ∨ j = c ∨ j = d := by simpa using hj'.2
  have hqk : k = a ∨ k = b ∨ k = c ∨ k = d := by simpa using hk'.2
  rcases hqi with rfl | rfl | rfl | rfl <;>
    rcases hqj with rfl | rfl | rfl | rfl <;>
    rcases hqk with rfl | rfl | rfl | rfl <;>
    simp_all [Finset.subset_iff]

namespace PlanarSimplicialComplex

variable {n : ℕ} {x : Fin n → Point2D} (K : PlanarSimplicialComplex x)

/-- The zero-dimensional faces, including vertices that are not incident to
any edge. -/
def vertices : Finset (Finset (Fin n)) := K.faces.filter fun s => s.card = 1

/-- The one-dimensional faces, including isolated edges. -/
def edges : Finset (Finset (Fin n)) := K.faces.filter fun s => s.card = 2

/-- The two-dimensional faces. -/
def triangles : Finset (Finset (Fin n)) := K.faces.filter fun s => s.card = 3

/-- The triangular faces incident to a given edge vertex set. -/
def incidentTriangles (e : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  K.triangles.filter fun t => e ⊆ t

/-- The union of the vertex indices appearing in the complex. -/
def vertexIndices : Finset (Fin n) := K.faces.biUnion id

/-- The geometric realization, allowing holes and disconnected components. -/
def realization : Set Point2D := ⋃ s ∈ K.faces, simplexHull x s

/-- Length assigned to an unordered finite edge. Summing distances over both
orders and dividing by two makes the value independent of any choice of
endpoint ordering. -/
noncomputable def edgeLength (e : Finset (Fin n)) : ℝ :=
  (∑ i ∈ e, ∑ j ∈ e, dist (x i) (x j)) / 2

/-- On a two-element edge, the symmetric ordered-pair definition is exactly
the Euclidean distance between its endpoints. -/
theorem edgeLength_eq_dist {e : Finset (Fin n)} (he : e.card = 2) :
    ∃ a b, a ≠ b ∧ e = {a, b} ∧ edgeLength (x := x) e = dist (x a) (x b) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  refine ⟨a, b, hab, rfl, ?_⟩
  simp [edgeLength, hab, dist_comm]

/-- The unordered-pair edge-length definition reduces to the distance for a
specified ordering of two distinct endpoints. -/
theorem edgeLength_pair_eq_dist {a b : Fin n} (hab : a ≠ b) :
    edgeLength (x := x) ({a, b} : Finset (Fin n)) = dist (x a) (x b) := by
  simp [edgeLength, hab, dist_comm]

/-- Total Euclidean length of all one-dimensional faces. -/
noncomputable def edgeLengthSum : ℝ := ∑ e ∈ K.edges, edgeLength (x := x) e

/-- Any nonempty finite edge set has a longest edge under the Euclidean edge
length. This supplies the extremal edge used by the Oler deletion argument. -/
theorem exists_longest_edge {K : PlanarSimplicialComplex x}
    (hne : K.edges.Nonempty) :
    ∃ e ∈ K.edges, ∀ f ∈ K.edges,
      edgeLength (x := x) f ≤ edgeLength (x := x) e := by
  classical
  exact Finset.exists_max_image K.edges (fun e => edgeLength (x := x) e) hne

set_option linter.style.haveILetI false in
/-- Among complexes with the same vertex indices and the same geometric
realization, one has minimum total edge length. This is a finite-set existence
argument; it does not assume convexity or a triangulation algorithm. -/
theorem exists_min_edgeLengthSum (K : PlanarSimplicialComplex x) :
    ∃ L : PlanarSimplicialComplex x,
      L.vertexIndices = K.vertexIndices ∧ L.realization = K.realization ∧
      ∀ M : PlanarSimplicialComplex x,
        M.vertexIndices = K.vertexIndices → M.realization = K.realization →
          L.edgeLengthSum ≤ M.edgeLengthSum := by
  classical
  letI : Fintype (PlanarSimplicialComplex x) :=
    Classical.choice (@nonempty_fintype (PlanarSimplicialComplex x)
      (finite_planarSimplicialComplex x))
  let admissible : Set (PlanarSimplicialComplex x) :=
    {L | L.vertexIndices = K.vertexIndices ∧ L.realization = K.realization}
  have hadmissible : admissible.Nonempty := ⟨K, rfl, rfl⟩
  obtain ⟨L, hL, hmin⟩ := Set.exists_min_image admissible
    (fun L => L.edgeLengthSum) (Set.toFinite admissible) hadmissible
  refine ⟨L, hL.1, hL.2, ?_⟩
  intro M hvertices hrealization
  exact hmin M ⟨hvertices, hrealization⟩

/-- Minimal total edge length compares the removed diagonal with a replacement
diagonal whenever a valid replacement complex has exactly the same other
edges, vertices, and realization. The construction and validity of that
replacement are supplied by the geometric edge-flip argument. -/
theorem edgeLength_le_of_edgeLengthSum_le_edgeFlip
    (L : PlanarSimplicialComplex x)
    (hsum : K.edgeLengthSum ≤ L.edgeLengthSum)
    (e f : Finset (Fin n)) (he : e ∈ K.edges) (hf : f ∉ K.edges)
    (hEdges : L.edges = insert f (K.edges.erase e)) :
    edgeLength (x := x) e ≤ edgeLength (x := x) f := by
  have hL : L.edgeLengthSum =
      (∑ g ∈ K.edges.erase e, edgeLength (x := x) g) + edgeLength (x := x) f := by
    simp [edgeLengthSum, hEdges, hf, add_comm]
  have hK : K.edgeLengthSum =
      (∑ g ∈ K.edges.erase e, edgeLength (x := x) g) + edgeLength (x := x) e := by
    rw [edgeLengthSum, ← Finset.sum_erase_add _ _ he]
  rw [hL, hK] at hsum
  linarith

/-- Minimal total edge length compares the removed diagonal with a replacement
diagonal whenever a valid replacement complex has exactly the same other
edges, vertices, and realization. The construction and validity of that
replacement are supplied by the geometric edge-flip argument. -/
theorem edgeLength_le_of_minimal_edgeFlip
    (L : PlanarSimplicialComplex x)
    (hmin : ∀ M : PlanarSimplicialComplex x,
      M.vertexIndices = K.vertexIndices → M.realization = K.realization →
        K.edgeLengthSum ≤ M.edgeLengthSum)
    (hvertices : L.vertexIndices = K.vertexIndices)
    (hrealization : L.realization = K.realization)
    (e f : Finset (Fin n)) (he : e ∈ K.edges) (hf : f ∉ K.edges)
    (hEdges : L.edges = insert f (K.edges.erase e)) :
    edgeLength (x := x) e ≤ edgeLength (x := x) f := by
  exact K.edgeLength_le_of_edgeLengthSum_le_edgeFlip L
    (hmin L hvertices hrealization) e f he hf hEdges

/-- The sum of the Euclidean areas of the two-dimensional faces. Its equality
with the measure of the realization is a finite additivity theorem to be
established alongside the geometric incidence lemmas. -/
noncomputable def area : ENNReal := ∑ s ∈ K.triangles, volume (simplexHull x s)

/-- Euler characteristic `V - E + F`, with all counts computed from the
finite face sets. -/
def eulerCharacteristic : ℤ :=
  (K.vertices.card : ℤ) - K.edges.card + K.triangles.card

/-- Euler characteristic is unchanged when one edge and one triangle are
added while the vertex set is fixed. This is the numerical update needed when
a polygon pocket is filled by one triangle and its new diagonal. -/
theorem eulerCharacteristic_eq_of_add_edge_add_triangle
    {L : PlanarSimplicialComplex x}
    (hvertices : L.vertices.card = K.vertices.card)
    (hedges : L.edges.card = K.edges.card + 1)
    (htriangles : L.triangles.card = K.triangles.card + 1) :
    L.eulerCharacteristic = K.eulerCharacteristic := by
  simp only [eulerCharacteristic]
  omega

/-- Weighted one-dimensional measure with each edge counted according to its
number of incident triangles: `2 - e` copies of its length. This agrees with
the perimeter convention in Folkman--Graham, including isolated edges. -/
noncomputable def perimeter : ℝ :=
  ∑ e ∈ K.edges,
    ((2 - (K.incidentTriangles e).card : ℕ) : ℝ) * edgeLength (x := x) e

/-- The right-hand side of the planar Oler bound, evaluated on a finite
complex. The area is finite because it is a finite sum of triangle volumes. -/
noncomputable def olerFunctional : ℝ :=
  (2 / Real.sqrt 3) * K.area.toReal + K.perimeter / 2 + K.eulerCharacteristic

set_option linter.style.haveILetI false in
/-- Among complexes preserving the vertex set, realization, edge count,
area, perimeter, and Euler characteristic of `K`, one has minimum total edge
length. The constrained family is finite and contains `K`; this avoids any
need to prove those invariants depend only on the realization. -/
theorem exists_min_edgeLengthSum_with_invariants (K : PlanarSimplicialComplex x) :
    ∃ L : PlanarSimplicialComplex x,
      L.vertexIndices = K.vertexIndices ∧ L.realization = K.realization ∧
      L.edges.card = K.edges.card ∧ L.area = K.area ∧
      L.perimeter = K.perimeter ∧
      L.eulerCharacteristic = K.eulerCharacteristic ∧
      ∀ M : PlanarSimplicialComplex x,
        M.vertexIndices = K.vertexIndices → M.realization = K.realization →
        M.edges.card = K.edges.card → M.area = K.area →
        M.perimeter = K.perimeter → M.eulerCharacteristic = K.eulerCharacteristic →
        L.edgeLengthSum ≤ M.edgeLengthSum := by
  classical
  letI : Fintype (PlanarSimplicialComplex x) :=
    Classical.choice (@nonempty_fintype (PlanarSimplicialComplex x)
      (finite_planarSimplicialComplex x))
  let admissible : Set (PlanarSimplicialComplex x) :=
    {L | L.vertexIndices = K.vertexIndices ∧ L.realization = K.realization ∧
      L.edges.card = K.edges.card ∧ L.area = K.area ∧
      L.perimeter = K.perimeter ∧
      L.eulerCharacteristic = K.eulerCharacteristic}
  have hadmissible : admissible.Nonempty := ⟨K, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨L, hL, hmin⟩ := Set.exists_min_image admissible
    (fun L => L.edgeLengthSum) (Set.toFinite admissible) hadmissible
  refine ⟨L, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1,
    hL.2.2.2.2.2, ?_⟩
  intro M hvertices hrealization hedges harea hperimeter heuler
  exact hmin M ⟨hvertices, hrealization, hedges, harea, hperimeter, heuler⟩

/-- The realization of a finite face has finite planar measure, since it is
the convex hull of finitely many points. -/
theorem simplexHull_volume_ne_top (s : Finset (Fin n)) :
    volume (simplexHull x s) ≠ ⊤ := by
  unfold simplexHull
  exact ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne

/-- Every finite complex has finite total face area. -/
theorem area_ne_top : K.area ≠ ⊤ := by
  rw [area, ENNReal.sum_ne_top]
  intro t ht
  exact simplexHull_volume_ne_top (x := x) t

/-- The indexed convex hull of a three-element face is the corresponding
Euclidean triangle, with no orientation requirement on the index order. -/
theorem simplexHull_triple_eq_triangle_toSet (a b c : Fin n) :
    simplexHull x ({a, b, c} : Finset (Fin n)) =
      (⟨x a, x b, x c⟩ : Triangle).toSet := by
  let T : Triangle := ⟨x a, x b, x c⟩
  have himage : x '' (({a, b, c} : Finset (Fin n)) : Set (Fin n)) =
      ({x a, x b, x c} : Set Point2D) := by
    rw [← Finset.coe_image]
    simp
  change convexHull ℝ (x '' (({a, b, c} : Finset (Fin n)) : Set (Fin n))) = _
  rw [himage]
  rfl

/-- If the image vertices of two indexed faces are jointly affine
independent, their simplex hulls meet exactly in the hull of their common
indexed vertices. This is the Mathlib affine-independent simplex intersection
lemma transported through an injective point configuration. -/
theorem simplexHull_inter_eq_of_affineIndependent_union
    (s t : Finset (Fin n)) (hinj : Function.Injective x)
    (hind : AffineIndependent ℝ
      ((↑) : ↑(Finset.image x s ∪ Finset.image x t) → Point2D)) :
    simplexHull x s ∩ simplexHull x t = simplexHull x (s ∩ t) := by
  classical
  have h := hind.convexHull_inter'
  rw [← Finset.coe_inter] at h
  rw [← Finset.image_inter s t hinj] at h
  simpa only [simplexHull, ← Finset.coe_image] using h.symm

/-- The measure of the convex hull of three indexed points is the absolute
orientation divided by two. -/
theorem volume_simplexHull_triple (a b c : Fin n) :
    volume (simplexHull x ({a, b, c} : Finset (Fin n))) =
      ENNReal.ofReal (|orient (x a) (x b) (x c)| / 2) := by
  let T : Triangle := ⟨x a, x b, x c⟩
  have hreal : simplexHull x ({a, b, c} : Finset (Fin n)) = T.toSet := by
    simpa [T] using simplexHull_triple_eq_triangle_toSet (x := x) a b c
  rw [hreal, volume_toSet]
  simp [T, Triangle.signedArea2]

/-- Removing an isolated one-dimensional face preserves the simplicial
complex structure. The edge's endpoints remain as zero-dimensional faces by
face closure. -/
def deleteIsolatedEdge (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t) : PlanarSimplicialComplex x where
  faces := K.faces.erase e
  vertices_injective := K.vertices_injective
  face_nonempty := by
    intro s hs
    exact K.face_nonempty (Finset.mem_erase.mp hs).2
  face_card_le_three := by
    intro s hs
    exact K.face_card_le_three (Finset.mem_erase.mp hs).2
  face_affineIndependent := by
    intro s hs
    exact K.face_affineIndependent (Finset.mem_erase.mp hs).2
  face_closed := by
    intro s t hs hts ht
    have hsK := (Finset.mem_erase.mp hs).2
    have htK := K.face_closed hsK hts ht
    apply Finset.mem_erase.mpr
    refine ⟨?_, htK⟩
    intro hte
    subst t
    have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
    have hscard := K.face_card_le_three hsK
    by_cases hle : s.card ≤ 2
    · have hes : e = s := by
        apply Finset.eq_of_subset_of_card_le hts
        omega
      exact (Finset.mem_erase.mp hs).1 hes.symm
    · have hs3 : s.card = 3 := by omega
      have htri : s ∈ K.triangles := Finset.mem_filter.mpr ⟨hsK, hs3⟩
      exact hfree s htri hts
  geometric_intersection := by
    intro s t hs ht
    exact K.geometric_intersection (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp ht).2

/-- Remove an edge and the unique triangle incident to it. The other two
edges and all vertices of the triangle remain as faces. -/
def deleteBoundaryTriangle (e t : Finset (Fin n))
    (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t}) : PlanarSimplicialComplex x where
  faces := (K.faces.erase e).erase t
  vertices_injective := K.vertices_injective
  face_nonempty := by
    intro s hs
    exact K.face_nonempty ((Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2)
  face_card_le_three := by
    intro s hs
    exact K.face_card_le_three ((Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2)
  face_affineIndependent := by
    intro s hs
    exact K.face_affineIndependent ((Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2)
  face_closed := by
    intro s u hs hus hu
    have hsEraseT := Finset.mem_erase.mp hs
    have hsEraseE := Finset.mem_erase.mp hsEraseT.2
    have hsK := hsEraseE.2
    have huK := K.face_closed hsK hus hu
    have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
    have htcard : t.card = 3 := (Finset.mem_filter.mp ht).2
    have hneE : u ≠ e := by
      intro hue
      subst u
      have hscard := K.face_card_le_three hsK
      by_cases hle : s.card ≤ 2
      · have hes : e = s := by
          apply Finset.eq_of_subset_of_card_le hus
          omega
        exact hsEraseE.1 hes.symm
      · have hs3 : s.card = 3 := by omega
        have hsTri : s ∈ K.triangles := Finset.mem_filter.mpr ⟨hsK, hs3⟩
        have hsi : s ∈ K.incidentTriangles e := by
          exact Finset.mem_filter.mpr ⟨hsTri, hus⟩
        have hseq : s = t := by simpa [hinc] using hsi
        exact hsEraseT.1 hseq
    have hneT : u ≠ t := by
      intro hut
      subst u
      have htu : t ⊆ s := hus
      have hscard := K.face_card_le_three hsK
      have hts : t = s := Finset.eq_of_subset_of_card_le htu (by omega)
      exact hsEraseT.1 hts.symm
    apply Finset.mem_erase.mpr
    refine ⟨hneT, ?_⟩
    apply Finset.mem_erase.mpr
    exact ⟨hneE, huK⟩
  geometric_intersection := by
    intro s u hs hu
    exact K.geometric_intersection
      ((Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2)
      ((Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2)

/-- Remove an interior edge and its two incident triangles. The four outer
sides and all vertices remain. This operation is the two-face deletion used
in the Euler induction; the incidence hypothesis also excludes any other
triangle containing the removed edge. -/
def deleteInteriorEdgePair (e t u : Finset (Fin n))
    (he : e ∈ K.edges) (ht : t ∈ K.triangles) (hu : u ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t, u}) : PlanarSimplicialComplex x where
  faces := ((K.faces.erase e).erase t).erase u
  vertices_injective := K.vertices_injective
  face_nonempty := by
    intro s hs
    exact K.face_nonempty
      ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).2)
  face_card_le_three := by
    intro s hs
    exact K.face_card_le_three
      ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).2)
  face_affineIndependent := by
    intro s hs
    exact K.face_affineIndependent
      ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).2)
  face_closed := by
    intro s v hs hvs hv
    have hsU := Finset.mem_erase.mp hs
    have hsT := Finset.mem_erase.mp hsU.2
    have hsE := Finset.mem_erase.mp hsT.2
    have hsK := hsE.2
    have hvK := K.face_closed hsK hvs hv
    have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
    have htcard : t.card = 3 := (Finset.mem_filter.mp ht).2
    have hucard : u.card = 3 := (Finset.mem_filter.mp hu).2
    have hneE : v ≠ e := by
      intro hve
      subst v
      have hscard := K.face_card_le_three hsK
      by_cases hle : s.card ≤ 2
      · have hse : e = s := Finset.eq_of_subset_of_card_le hvs (by omega)
        exact hsE.1 hse.symm
      · have hs3 : s.card = 3 := by omega
        have htri : s ∈ K.triangles := Finset.mem_filter.mpr ⟨hsK, hs3⟩
        have hmem : s ∈ K.incidentTriangles e := Finset.mem_filter.mpr ⟨htri, hvs⟩
        rw [hinc] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hmem | hmem
        · exact hsT.1 hmem
        · exact hsU.1 hmem
    have hneT : v ≠ t := by
      intro hvt
      subst v
      have hscard := K.face_card_le_three hsK
      have hts : t = s := Finset.eq_of_subset_of_card_le hvs (by omega)
      exact hsT.1 hts.symm
    have hneU : v ≠ u := by
      intro hvu
      subst v
      have hscard := K.face_card_le_three hsK
      have hus : u = s := Finset.eq_of_subset_of_card_le hvs (by omega)
      exact hsU.1 hus.symm
    apply Finset.mem_erase.mpr
    refine ⟨hneU, ?_⟩
    apply Finset.mem_erase.mpr
    refine ⟨hneT, ?_⟩
    exact Finset.mem_erase.mpr ⟨hneE, hvK⟩
  geometric_intersection := by
    intro s v hs hv
    exact K.geometric_intersection
      ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).2)
      ((Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2)

/-- After deleting an edge and both triangles incident to it, no retained face
can still contain the deleted edge as a subset. -/
theorem not_subset_face_deleteInteriorEdgePair
    (e t u : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t, u}) :
    ∀ s ∈ (K.deleteInteriorEdgePair e t u he ht hu hinc).faces,
      ¬ e ⊆ s := by
  intro s hs hsub
  have hs' : s ∈ ((K.faces.erase e).erase t).erase u := by
    simpa [deleteInteriorEdgePair] using hs
  rcases Finset.mem_erase.mp hs' with ⟨hsu, hsT⟩
  rcases Finset.mem_erase.mp hsT with ⟨hst, hsE⟩
  rcases Finset.mem_erase.mp hsE with ⟨hse, hsK⟩
  have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
  have hscard := K.face_card_le_three hsK
  by_cases hsmall : s.card ≤ 2
  · have heq : e = s := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hse heq.symm
  · have hscard3 : s.card = 3 := by omega
    have htri : s ∈ K.triangles := Finset.mem_filter.mpr ⟨hsK, hscard3⟩
    have hinc' : s ∈ K.incidentTriangles e := Finset.mem_filter.mpr ⟨htri, hsub⟩
    rw [hinc] at hinc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hinc'
    rcases hinc' with hst' | hsu'
    · exact hst hst'
    · exact hsu hsu'

/-- The two-face deletion preserves all vertices and removes just the central
edge and the two incident triangular faces. -/
theorem faces_deleteInteriorEdgePair
    (e t u : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t, u}) :
    (K.deleteInteriorEdgePair e t u he ht hu hinc).vertices = K.vertices ∧
    (K.deleteInteriorEdgePair e t u he ht hu hinc).edges = K.edges.erase e ∧
    (K.deleteInteriorEdgePair e t u he ht hu hinc).triangles =
      (K.triangles.erase t).erase u := by
  classical
  have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
  have htcard : t.card = 3 := (Finset.mem_filter.mp ht).2
  have hucard : u.card = 3 := (Finset.mem_filter.mp hu).2
  have hnotVertex (v : Finset (Fin n)) (hv : v.card = 1) :
      v ≠ e ∧ v ≠ t ∧ v ≠ u := by
    have hve : v ≠ e := by
      intro h
      have := congrArg Finset.card h
      omega
    have hvt : v ≠ t := by
      intro h
      have := congrArg Finset.card h
      omega
    have hvu : v ≠ u := by
      intro h
      have := congrArg Finset.card h
      omega
    exact ⟨hve, hvt, hvu⟩
  have hnotEdgeTriangle (f : Finset (Fin n)) (hf : f.card = 2) :
      f ≠ t ∧ f ≠ u := by
    constructor <;> intro h <;> have := congrArg Finset.card h <;> omega
  have hnotTriangleEdge (f : Finset (Fin n)) (hf : f.card = 3) : f ≠ e := by
    intro h
    have := congrArg Finset.card h
    omega
  have hvertices :
      (K.deleteInteriorEdgePair e t u he ht hu hinc).vertices = K.vertices := by
    ext v
    simp only [vertices, deleteInteriorEdgePair, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hneU, hneT, hneE, hmem⟩, hcard⟩
      exact ⟨hmem, hcard⟩
    · rintro ⟨hmem, hcard⟩
      rcases hnotVertex v hcard with ⟨hneE, hneT, hneU⟩
      exact ⟨⟨hneU, hneT, hneE, hmem⟩, hcard⟩
  have hedges :
      (K.deleteInteriorEdgePair e t u he ht hu hinc).edges = K.edges.erase e := by
    ext f
    simp only [edges, deleteInteriorEdgePair, Finset.mem_filter, Finset.mem_erase]
    simp only [and_assoc]
    constructor
    · rintro ⟨hneU, hneT, hneE, hmem, hcard⟩
      exact ⟨hneE, hmem, hcard⟩
    · rintro ⟨hneE, hmem, hcard⟩
      rcases hnotEdgeTriangle f hcard with ⟨hneT, hneU⟩
      exact ⟨hneU, hneT, hneE, hmem, hcard⟩
  have htriangles :
      (K.deleteInteriorEdgePair e t u he ht hu hinc).triangles =
        (K.triangles.erase t).erase u := by
    ext f
    simp only [triangles, deleteInteriorEdgePair, Finset.mem_filter, Finset.mem_erase]
    simp only [and_assoc]
    constructor
    · rintro ⟨hneU, hneT, hneE, hmem, hcard⟩
      exact ⟨hneU, hneT, hmem, hcard⟩
    · rintro ⟨hneU, hneT, hmem, hcard⟩
      exact ⟨hneU, hneT, hnotTriangleEdge f hcard, hmem, hcard⟩
  exact ⟨hvertices, hedges, htriangles⟩

/-- Removing an interior edge and its two incident triangles lowers Euler
characteristic by one. -/
theorem eulerCharacteristic_deleteInteriorEdgePair
    (e t u : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles) (htu : t ≠ u)
    (hinc : K.incidentTriangles e = {t, u}) :
    (K.deleteInteriorEdgePair e t u he ht hu hinc).eulerCharacteristic =
      K.eulerCharacteristic - 1 := by
  classical
  obtain ⟨hvertices, hedges, htriangles⟩ :=
    K.faces_deleteInteriorEdgePair e t u he ht hu hinc
  have hurest : u ∈ K.triangles.erase t :=
    Finset.mem_erase.mpr ⟨Ne.symm htu, hu⟩
  have hEdgesNat : (K.edges.erase e).card = K.edges.card - 1 :=
    Finset.card_erase_of_mem he
  have hTrianglesNat : ((K.triangles.erase t).erase u).card =
      K.triangles.card - 2 := by
    rw [Finset.card_erase_of_mem hurest, Finset.card_erase_of_mem ht]
    omega
  have htriNontrivial : (K.triangles).Nontrivial := ⟨t, ht, u, hu, htu⟩
  have htwoTriangles : 2 ≤ K.triangles.card := htriNontrivial.two_le_card
  have hEdgesInt : ((K.edges.erase e).card : ℤ) =
      (K.edges.card : ℤ) - 1 := by
    rw [hEdgesNat, Nat.cast_sub (by
      have hpos : 0 < K.edges.card := Finset.card_pos.mpr ⟨e, he⟩
      omega)]
    norm_num
  have hTrianglesInt : (((K.triangles.erase t).erase u).card : ℤ) =
      (K.triangles.card : ℤ) - 2 := by
    rw [hTrianglesNat, Nat.cast_sub htwoTriangles]
    norm_num
  rw [eulerCharacteristic, eulerCharacteristic, hvertices, hedges, htriangles,
    hEdgesInt, hTrianglesInt]
  ring_nf

/-- The two-face deletion removes exactly the area of its two triangular
faces from the finite area sum. -/
theorem area_deleteInteriorEdgePair
    (e t u : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles) (htu : t ≠ u)
    (hinc : K.incidentTriangles e = {t, u}) :
    (K.deleteInteriorEdgePair e t u he ht hu hinc).area +
        volume (simplexHull x t) + volume (simplexHull x u) = K.area := by
  classical
  have ⟨_, _, htriangles⟩ := K.faces_deleteInteriorEdgePair e t u he ht hu hinc
  have hurest : u ∈ K.triangles.erase t :=
    Finset.mem_erase.mpr ⟨Ne.symm htu, hu⟩
  rw [area, area, htriangles]
  calc
    (∑ f ∈ (K.triangles.erase t).erase u, volume (simplexHull x f)) +
        volume (simplexHull x t) + volume (simplexHull x u) =
      (∑ f ∈ K.triangles.erase t, volume (simplexHull x f)) +
        volume (simplexHull x t) := by
          rw [← Finset.sum_erase_add _ _ hurest]
          ring
    _ = ∑ f ∈ K.triangles, volume (simplexHull x f) :=
      Finset.sum_erase_add _ _ ht

/-- Every edge loses exactly the two specified incident faces, if present,
under the two-face deletion. -/
theorem incidentTriangles_deleteInteriorEdgePair
    (e t u f : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t, u}) :
    (K.deleteInteriorEdgePair e t u he ht hu hinc).incidentTriangles f =
      ((K.incidentTriangles f).erase t).erase u := by
  classical
  obtain ⟨_, _, htriangles⟩ := K.faces_deleteInteriorEdgePair e t u he ht hu hinc
  ext v
  simp only [incidentTriangles, htriangles, Finset.mem_filter, Finset.mem_erase]
  simp only [and_assoc]

/-- Removing two incident triangles increases an edge's perimeter
multiplicity once for each removed triangle containing that edge. -/
theorem perimeterMultiplicity_deleteInteriorEdgePair
    (e t u f : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles) (htu : t ≠ u)
    (hinc : K.incidentTriangles e = {t, u}) (hf : f ∈ K.edges)
    (hle : (K.incidentTriangles f).card ≤ 2) :
    2 - ((K.deleteInteriorEdgePair e t u he ht hu hinc).incidentTriangles f).card =
      (2 - (K.incidentTriangles f).card) + (if f ⊆ t then 1 else 0) +
        (if f ⊆ u then 1 else 0) := by
  classical
  have hnew := K.incidentTriangles_deleteInteriorEdgePair e t u f he ht hu hinc
  have hfc : f.card = 2 := (Finset.mem_filter.mp hf).2
  have hft (h : f ⊆ t) : t ∈ K.incidentTriangles f :=
    Finset.mem_filter.mpr ⟨ht, h⟩
  have hfu (h : f ⊆ u) : u ∈ K.incidentTriangles f :=
    Finset.mem_filter.mpr ⟨hu, h⟩
  have htmem (h : ¬ f ⊆ t) : t ∉ K.incidentTriangles f := by
    intro htmem
    exact h (Finset.mem_filter.mp htmem).2
  have humem (h : ¬ f ⊆ u) : u ∉ K.incidentTriangles f := by
    intro humem
    exact h (Finset.mem_filter.mp humem).2
  rw [hnew, Finset.card_erase_eq_ite, Finset.card_erase_eq_ite]
  by_cases hft' : f ⊆ t <;> by_cases hfu' : f ⊆ u
  · have hcard : 2 ≤ (K.incidentTriangles f).card :=
      (Finset.Nontrivial.two_le_card ⟨t, hft hft', u, hfu hfu', htu⟩)
    simp [hft hft', hfu hfu', hft', hfu', Ne.symm htu]
    omega
  · have hpos : 0 < (K.incidentTriangles f).card :=
      Finset.card_pos.mpr ⟨t, hft hft'⟩
    simp [hft hft', humem hfu', hft', hfu']
    omega
  · have hpos : 0 < (K.incidentTriangles f).card :=
      Finset.card_pos.mpr ⟨u, hfu hfu'⟩
    simp [htmem hft', hfu hfu', hft', hfu']
    omega
  · simp [htmem hft', humem hfu', hft', hfu']

/-- Deleting an isolated edge increases the Euler characteristic by one. -/
theorem eulerCharacteristic_deleteIsolatedEdge
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t) :
    (K.deleteIsolatedEdge e he hfree).eulerCharacteristic = K.eulerCharacteristic + 1 := by
  classical
  have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
  have hnotVertex (v : Finset (Fin n)) (hv : v.card = 1) : v ≠ e := by
    intro h
    have hcard' : v.card = e.card := congrArg Finset.card h
    omega
  have hnotTriangle (t : Finset (Fin n)) (ht : t.card = 3) : t ≠ e := by
    intro h
    have hcard' : t.card = e.card := congrArg Finset.card h
    omega
  have hvertices : (K.deleteIsolatedEdge e he hfree).vertices = K.vertices := by
    ext v
    simp only [vertices, deleteIsolatedEdge, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hmem⟩, hcard⟩
      exact ⟨hmem, hcard⟩
    · rintro ⟨hmem, hcard⟩
      exact ⟨⟨hnotVertex v hcard, hmem⟩, hcard⟩
  have htriangles : (K.deleteIsolatedEdge e he hfree).triangles = K.triangles := by
    ext t
    simp only [triangles, deleteIsolatedEdge, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hmem⟩, hcard⟩
      exact ⟨hmem, hcard⟩
    · rintro ⟨hmem, hcard⟩
      exact ⟨⟨hnotTriangle t hcard, hmem⟩, hcard⟩
  have hedges : (K.deleteIsolatedEdge e he hfree).edges = K.edges.erase e := by
    ext f
    simp only [edges, deleteIsolatedEdge, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [eulerCharacteristic, eulerCharacteristic, hvertices, htriangles, hedges,
    Finset.card_erase_of_mem he]
  rw [Nat.cast_sub (by
    have hpos : 0 < K.edges.card := Finset.card_pos.mpr ⟨e, he⟩
    omega)]
  ring_nf

/-- Deleting a boundary edge and its unique incident triangle preserves the
Euler characteristic: one edge and one triangle disappear, while the three
vertices remain. -/
theorem eulerCharacteristic_deleteBoundaryTriangle
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t}) :
    (K.deleteBoundaryTriangle e t he ht hinc).eulerCharacteristic = K.eulerCharacteristic := by
  classical
  have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
  have htcard : t.card = 3 := (Finset.mem_filter.mp ht).2
  have hnotVertex (v : Finset (Fin n)) (hv : v.card = 1) : v ≠ e ∧ v ≠ t := by
    constructor
    · intro h
      have hcard' : v.card = e.card := congrArg Finset.card h
      omega
    · intro h
      have hcard' : v.card = t.card := congrArg Finset.card h
      omega
  have hnotEdgeOfTriangle (f : Finset (Fin n)) (hf : f.card = 2) : f ≠ t := by
    intro h
    have hcard' : f.card = t.card := congrArg Finset.card h
    omega
  have hnotTriangleOfEdge (f : Finset (Fin n)) (hf : f.card = 3) : f ≠ e := by
    intro h
    have hcard' : f.card = e.card := congrArg Finset.card h
    omega
  have hvertices : (K.deleteBoundaryTriangle e t he ht hinc).vertices = K.vertices := by
    ext v
    simp only [vertices, deleteBoundaryTriangle, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hneT, ⟨_, hmem⟩⟩, hcard⟩
      exact ⟨hmem, hcard⟩
    · rintro ⟨hmem, hcard⟩
      rcases hnotVertex v hcard with ⟨hneE, hneT⟩
      exact ⟨⟨hneT, ⟨hneE, hmem⟩⟩, hcard⟩
  have hedges : (K.deleteBoundaryTriangle e t he ht hinc).edges = K.edges.erase e := by
    ext f
    simp only [edges, deleteBoundaryTriangle, Finset.mem_filter, Finset.mem_erase]
    simp only [and_assoc]
    constructor
    · rintro ⟨hneT, hneE, hmem, hcard⟩
      exact ⟨hneE, hmem, hcard⟩
    · rintro ⟨hneE, hmem, hcard⟩
      exact ⟨hnotEdgeOfTriangle f hcard, hneE, hmem, hcard⟩
  have htriangles : (K.deleteBoundaryTriangle e t he ht hinc).triangles = K.triangles.erase t := by
    ext f
    simp only [triangles, deleteBoundaryTriangle, Finset.mem_filter, Finset.mem_erase]
    simp only [and_assoc]
    constructor
    · rintro ⟨hneT, hneE, hmem, hcard⟩
      exact ⟨hneT, hmem, hcard⟩
    · rintro ⟨hneT, hmem, hcard⟩
      exact ⟨hneT, hnotTriangleOfEdge f hcard, hmem, hcard⟩
  rw [eulerCharacteristic, eulerCharacteristic, hvertices, hedges, htriangles,
    Finset.card_erase_of_mem he, Finset.card_erase_of_mem ht]
  rw [Nat.cast_sub (by
    have hpos : 0 < K.edges.card := Finset.card_pos.mpr ⟨e, he⟩
    omega), Nat.cast_sub (by
    have hpos : 0 < K.triangles.card := Finset.card_pos.mpr ⟨t, ht⟩
    omega)]
  ring_nf

/-- Deleting a boundary edge and its unique incident triangle removes exactly
that triangle's area from the complex area sum. -/
theorem area_deleteBoundaryTriangle
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t}) :
    (K.deleteBoundaryTriangle e t he ht hinc).area +
      volume (simplexHull x t) = K.area := by
  classical
  have htriangles :
      (K.deleteBoundaryTriangle e t he ht hinc).triangles = K.triangles.erase t := by
    ext f
    simp only [triangles, deleteBoundaryTriangle, Finset.mem_filter, Finset.mem_erase]
    simp only [and_assoc]
    constructor
    · rintro ⟨hneT, hneE, hmem, hcard⟩
      exact ⟨hneT, hmem, hcard⟩
    · rintro ⟨hneT, hmem, hcard⟩
      have hneE : f ≠ e := by
        intro h
        have hcard' : f.card = e.card := congrArg Finset.card h
        have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
        omega
      exact ⟨hneT, hneE, hmem, hcard⟩
  rw [area, area, htriangles]
  exact Finset.sum_erase_add K.triangles (fun f => volume (simplexHull x f)) ht

/-- Deleting a boundary triangle removes precisely that triangle from the
incidence set of every edge. This records the local combinatorial change
needed to update the weighted perimeter. -/
theorem incidentTriangles_deleteBoundaryTriangle
    (e t f : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t}) :
    (K.deleteBoundaryTriangle e t he ht hinc).incidentTriangles f =
      (K.incidentTriangles f).erase t := by
  classical
  have htriangles :
      (K.deleteBoundaryTriangle e t he ht hinc).triangles = K.triangles.erase t := by
    ext u
    simp only [triangles, deleteBoundaryTriangle, Finset.mem_filter,
      Finset.mem_erase]
    simp only [and_assoc]
    constructor
    · rintro ⟨hneT, hneE, hu, hcard⟩
      exact ⟨hneT, hu, hcard⟩
    · rintro ⟨hneT, hu, hcard⟩
      have hneE : u ≠ e := by
        intro h
        subst u
        have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
        omega
      exact ⟨hneT, hneE, hu, hcard⟩
  ext u
  simp only [incidentTriangles, htriangles, Finset.mem_filter,
    Finset.mem_erase]
  tauto

/-- Removing an isolated edge does not change the sum of the areas of the
triangular faces. -/
theorem area_deleteIsolatedEdge
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t) :
    (K.deleteIsolatedEdge e he hfree).area = K.area := by
  have htriangles : (K.deleteIsolatedEdge e he hfree).triangles = K.triangles := by
    ext t
    simp only [deleteIsolatedEdge, triangles, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hmem⟩, hcard⟩
      exact ⟨hmem, hcard⟩
    · rintro ⟨hmem, hcard⟩
      have hne : t ≠ e := by
        intro h
        have hcard' : t.card = e.card := congrArg Finset.card h
        have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
        omega
      exact ⟨⟨hne, hmem⟩, hcard⟩
  simp only [area, htriangles]

/-- Removing an edge incident to no triangles reduces the weighted perimeter
by twice its length. -/
theorem perimeter_deleteIsolatedEdge
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t) :
    (K.deleteIsolatedEdge e he hfree).perimeter =
      K.perimeter - 2 * edgeLength (x := x) e := by
  classical
  let L := K.deleteIsolatedEdge e he hfree
  have htriangles : L.triangles = K.triangles := by
    ext t
    simp only [L, deleteIsolatedEdge, triangles, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hmem⟩, hcard⟩
      exact ⟨hmem, hcard⟩
    · rintro ⟨hmem, hcard⟩
      have hne : t ≠ e := by
        intro h
        have hcard' : t.card = e.card := congrArg Finset.card h
        have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
        omega
      exact ⟨⟨hne, hmem⟩, hcard⟩
  have hincident : K.incidentTriangles e = ∅ := by
    ext t
    simp only [incidentTriangles, Finset.mem_filter]
    constructor
    · rintro ⟨ht, hsub⟩
      simpa using (hfree t ht hsub)
    · intro h
      simp at h
  have hedges : L.edges = K.edges.erase e := by
    ext f
    simp only [L, deleteIsolatedEdge, edges, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hinci (f : Finset (Fin n)) : L.incidentTriangles f = K.incidentTriangles f := by
    ext t
    simp [incidentTriangles, htriangles]
  rw [show (K.deleteIsolatedEdge e he hfree).perimeter = L.perimeter from rfl]
  rw [perimeter, hedges]
  simp only [hinci]
  let weight := fun f : Finset (Fin n) =>
    ((2 - (K.incidentTriangles f).card : ℕ) : ℝ) * edgeLength (x := x) f
  change (∑ f ∈ K.edges.erase e, weight f) =
    (∑ f ∈ K.edges, weight f) - 2 * edgeLength (x := x) e
  have hsum : (∑ f ∈ K.edges.erase e, weight f) + weight e =
      ∑ f ∈ K.edges, weight f := Finset.sum_erase_add K.edges weight he
  have hweight : weight e = 2 * edgeLength (x := x) e := by
    simp [weight, hincident]
  rw [← hsum, hweight]
  ring

/-- In the incidence-zero case, deleting an edge of length at least one does
not increase the Oler right-hand side. -/
theorem olerFunctional_deleteIsolatedEdge
    (e : Finset (Fin n)) (he : e ∈ K.edges)
    (hfree : ∀ t ∈ K.triangles, ¬ e ⊆ t)
    (hlen : 1 ≤ edgeLength (x := x) e) :
    (K.deleteIsolatedEdge e he hfree).olerFunctional ≤ K.olerFunctional := by
  rw [olerFunctional, olerFunctional, area_deleteIsolatedEdge,
    perimeter_deleteIsolatedEdge, eulerCharacteristic_deleteIsolatedEdge]
  simp only [Int.cast_add, Int.cast_one]
  nlinarith

theorem mem_vertexIndices_of_mem_face {i : Fin n} {s : Finset (Fin n)}
    (hs : s ∈ K.faces) (hi : i ∈ s) : i ∈ K.vertexIndices := by
  exact Finset.mem_biUnion.mpr ⟨s, hs, hi⟩

theorem face_subset_vertexIndices {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    s ⊆ K.vertexIndices := by
  intro i hi
  exact K.mem_vertexIndices_of_mem_face hs hi

/-- In a face-closed simplicial complex, the union of all face vertices is
already the union of its singleton faces. -/
theorem vertexIndices_eq_biUnion_vertices :
    K.vertexIndices = K.vertices.biUnion id := by
  classical
  ext i
  simp only [vertexIndices, Finset.mem_biUnion, vertices, Finset.mem_filter]
  constructor
  · rintro ⟨s, hs, hi⟩
    refine ⟨{i}, ?_, by simp⟩
    refine ⟨K.face_closed hs ?_ (by simp), by simp⟩
    intro j hj
    have hji : j = i := by simpa using hj
    simpa [hji] using hi
  · rintro ⟨s, hs, hi⟩
    exact ⟨s, hs.1, hi⟩

theorem vertex_mem_faces {v : Finset (Fin n)} (hv : v ∈ K.vertices) : v ∈ K.faces :=
  (Finset.mem_filter.mp hv).1

theorem edge_mem_faces {e : Finset (Fin n)} (he : e ∈ K.edges) : e ∈ K.faces :=
  (Finset.mem_filter.mp he).1

theorem triangle_mem_faces {t : Finset (Fin n)} (ht : t ∈ K.triangles) : t ∈ K.faces :=
  (Finset.mem_filter.mp ht).1

/-- A two-vertex set which is not an edge cannot be contained in any face:
closure under nonempty subsets would otherwise make it an edge. -/
theorem not_subset_face_of_not_edge {e : Finset (Fin n)}
    (hecard : e.card = 2) (hnot : e ∉ K.edges) :
    ∀ s ∈ K.faces, ¬ e ⊆ s := by
  intro s hs hsub
  have hpos : 0 < e.card := by rw [hecard]; omega
  have henonempty : e.Nonempty := Finset.card_pos.mp hpos
  have heface := K.face_closed hs hsub henonempty
  exact hnot (Finset.mem_filter.mpr ⟨heface, hecard⟩)

theorem card_eq_one_of_mem_vertices {v : Finset (Fin n)} (hv : v ∈ K.vertices) :
    v.card = 1 := (Finset.mem_filter.mp hv).2

theorem card_eq_two_of_mem_edges {e : Finset (Fin n)} (he : e ∈ K.edges) :
    e.card = 2 := (Finset.mem_filter.mp he).2

theorem card_eq_three_of_mem_triangles {t : Finset (Fin n)} (ht : t ∈ K.triangles) :
    t.card = 3 := (Finset.mem_filter.mp ht).2

/-- Affine independence of a triangular face implies that the orientation of
any ordering of its three vertices is nonzero. -/
theorem orient_ne_zero_of_triangle_face {a b c : Fin n}
    (ht : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (hdistinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    orient (x a) (x b) (x c) ≠ 0 := by
  let e : Fin 3 ↪ {i // i ∈ ({a, b, c} : Finset (Fin n))} := {
    toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩]
    inj' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  }
  have hAI := (K.face_affineIndependent (K.triangle_mem_faces ht)).comp_embedding e
  change AffineIndependent ℝ (fun i : Fin 3 => x (e i).val) at hAI
  have htuple : (fun i : Fin 3 => x (e i).val) = ![x a, x b, x c] := by
    funext i
    fin_cases i <;> rfl
  rw [htuple] at hAI
  exact (orient_ne_zero_iff_affineIndependent _ _ _).2 hAI

/-- A triangle containing a two-vertex edge has a unique third vertex. -/
theorem existsUnique_thirdVertex {e t : Finset (Fin n)}
    (het : e ⊆ t) (he : e.card = 2) (ht : t.card = 3) :
    ∃! w, w ∈ t ∧ w ∉ e := by
  have hdiff : (t \ e).card = 1 := by
    rw [Finset.card_sdiff_of_subset het, ht, he]
  obtain ⟨w, hdiff_eq⟩ := Finset.card_eq_one.mp hdiff
  refine ⟨w, ?_, ?_⟩
  · have hw : w ∈ t ∧ w ∉ e := by
      have hw' : w ∈ t\ e := by rw [hdiff_eq]; simp
      exact Finset.mem_sdiff.mp hw'
    exact hw
  · intro v hv
    have hv' : v ∈ t \ e := Finset.mem_sdiff.mpr hv
    rw [hdiff_eq] at hv'
    exact Finset.mem_singleton.mp hv'

/-- Select the third vertex of a triangle containing a fixed edge. The
default value is used outside that incidence condition, so the selection is
total and can be used to define an orientation label on a finite family. -/
noncomputable def thirdVertex (e t : Finset (Fin n)) (he : e.card = 2) : Fin n := by
  classical
  exact if h : e ⊆ t ∧ t.card = 3 then
    Classical.choose (existsUnique_thirdVertex h.1 he h.2)
  else Classical.choose (Finset.card_pos.mp (by omega : 0 < e.card))

theorem thirdVertex_spec {e t : Finset (Fin n)} (he : e.card = 2)
    (h : e ⊆ t ∧ t.card = 3) :
    thirdVertex e t he ∈ t ∧ thirdVertex e t he ∉ e := by
  classical
  simp only [thirdVertex, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_thirdVertex h.1 he h.2)).1

/-- The exact face-intersection axiom of a planar complex implies that two
triangular faces sharing exactly the edge `{a,b}` have disjoint interiors,
once the first triangle is oriented counterclockwise. -/
theorem disjoint_triangle_interiors_of_edge_face_pair
    {a b c d : Fin n}
    (h₁ : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (h₂ : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (habc : 0 < orient (x a) (x b) (x c))
    (hdistinct : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d) :
    Disjoint (interior (convexHull ℝ ({x a, x b, x c} : Set Point2D)))
      (interior (convexHull ℝ ({x a, x b, x d} : Set Point2D))) := by
  have hfaces := K.geometric_intersection (K.triangle_mem_faces h₁) (K.triangle_mem_faces h₂)
  rcases hdistinct with ⟨hab, hac, hbc, had, hbd, hcd⟩
  have hindices : ({a, b, c} : Finset (Fin n)) ∩ {a, b, d} = {a, b} := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hsimplex₁ : simplexHull x ({a, b, c} : Finset (Fin n)) =
      convexHull ℝ ({x a, x b, x c} : Set Point2D) := by
    simp [simplexHull, Set.image_insert_eq]
  have hsimplex₂ : simplexHull x ({a, b, d} : Finset (Fin n)) =
      convexHull ℝ ({x a, x b, x d} : Set Point2D) := by
    simp [simplexHull, Set.image_insert_eq]
  have hsimplex₃ : simplexHull x ({a, b} : Finset (Fin n)) =
      convexHull ℝ ({x a, x b} : Set Point2D) := by
    simp [simplexHull, Set.image_insert_eq]
  rw [hindices, hsimplex₁, hsimplex₂, hsimplex₃] at hfaces
  exact disjoint_triangle_interiors_of_inter_eq_edge habc hfaces

/-- In a planar simplicial complex, two triangular faces sharing an edge lie
on opposite sides of its supporting line. The fourth vertex is assumed
noncollinear with the shared edge; nondegeneracy of a face supplies this in
applications. -/
theorem orient_lt_zero_of_shared_edge_faces
    {a b c d : Fin n}
    (h₁ : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (h₂ : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (habc : 0 < orient (x a) (x b) (x c))
    (hdistinct : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d) :
    orient (x a) (x b) (x d) < 0 := by
  rcases hdistinct with ⟨hab, hac, hbc, had, hbd, hcd⟩
  have habd_ne := K.orient_ne_zero_of_triangle_face h₂ ⟨hab, had, hbd⟩
  rcases lt_or_gt_of_ne habd_ne with habd_neg | habd_pos
  · exact habd_neg
  · have hdisj := K.disjoint_triangle_interiors_of_edge_face_pair
      h₁ h₂ habc ⟨hab, hac, hbc, had, hbd, hcd⟩
    obtain ⟨f, u, hf0, hf1, hf2⟩ := exists_separating_line habc habd_pos hdisj
    have ha₁ : f (x a) ≤ u := hf1 (x a) (subset_convexHull ℝ _ (by simp))
    have ha₂ : u ≤ f (x a) := hf2 (x a) (subset_convexHull ℝ _ (by simp))
    have hb₁ : f (x b) ≤ u := hf1 (x b) (subset_convexHull ℝ _ (by simp))
    have hb₂ : u ≤ f (x b) := hf2 (x b) (subset_convexHull ℝ _ (by simp))
    have haf : f (x a) = u := le_antisymm ha₁ ha₂
    have hbf : f (x b) = u := le_antisymm hb₁ hb₂
    have hc₁ : f (x c) ≤ u := hf1 (x c) (subset_convexHull ℝ _ (by simp))
    have hd₂ : u ≤ f (x d) := hf2 (x d) (subset_convexHull ℝ _ (by simp))
    have hc_ne : f (x c) ≠ u := by
      intro heq
      exact (ne_of_gt habc) (orient_eq_zero_of_level hf0 haf hbf heq)
    have hd_ne : f (x d) ≠ u := by
      intro heq
      exact habd_ne (orient_eq_zero_of_level hf0 haf hbf heq)
    have hc_lt : f (x c) < u := lt_of_le_of_ne hc₁ hc_ne
    have hd_gt : u < f (x d) := lt_of_le_of_ne hd₂ (Ne.symm hd_ne)
    have hratio := orient_mul_map_sub_eq_of_map_eq f (haf.trans hbf.symm)
      (c := x c) (d := x d)
    have hleft : 0 < orient (x a) (x b) (x c) * (f (x d) - f (x a)) :=
      mul_pos habc (by rw [haf]; exact sub_pos.mpr hd_gt)
    have hright : orient (x a) (x b) (x d) * (f (x c) - f (x a)) < 0 :=
      mul_neg_of_pos_of_neg habd_pos (by rw [haf]; exact sub_neg.mpr hc_lt)
    linarith

/-- The two nonzero orientations of triangular faces incident to one edge
have negative product, regardless of their vertex ordering. -/
theorem orient_mul_neg_of_shared_edge_faces
    {a b c d : Fin n}
    (h₁ : ({a, b, c} : Finset (Fin n)) ∈ K.triangles)
    (h₂ : ({a, b, d} : Finset (Fin n)) ∈ K.triangles)
    (hdistinct : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d) :
    orient (x a) (x b) (x c) * orient (x a) (x b) (x d) < 0 := by
  rcases hdistinct with ⟨hab, hac, hbc, had, hbd, hcd⟩
  have h₁ne := K.orient_ne_zero_of_triangle_face h₁ ⟨hab, hac, hbc⟩
  have h₂ne := K.orient_ne_zero_of_triangle_face h₂ ⟨hab, had, hbd⟩
  rcases lt_or_gt_of_ne h₁ne with h₁neg | h₁pos
  · have h₂pos : 0 < orient (x a) (x b) (x d) := by
      rcases lt_or_gt_of_ne h₂ne with h₂neg | h₂pos
      ·
        have h₂' : ({b, a, d} : Finset (Fin n)) ∈ K.triangles := by
          simpa [Finset.insert_comm] using h₂
        have h₁' : ({b, a, c} : Finset (Fin n)) ∈ K.triangles := by
          simpa [Finset.insert_comm] using h₁
        have hswap := K.orient_lt_zero_of_shared_edge_faces
          (a := b) (b := a) (c := d) (d := c) h₂' h₁'
          (by rw [orient_swap₁₂]; linarith)
          ⟨hab.symm, hbd, had, hbc, hac, hcd.symm⟩
        rw [orient_swap₁₂] at hswap
        linarith
      · exact h₂pos
    exact mul_neg_of_neg_of_pos h₁neg h₂pos
  · have h₂neg := K.orient_lt_zero_of_shared_edge_faces h₁ h₂ h₁pos
      ⟨hab, hac, hbc, had, hbd, hcd⟩
    exact mul_neg_of_pos_of_neg h₁pos h₂neg

theorem mem_incidentTriangles_iff {e t : Finset (Fin n)} :
    t ∈ K.incidentTriangles e ↔ t ∈ K.triangles ∧ e ⊆ t := by
  simp [incidentTriangles]

/-- An incident triangular face is exactly the three-vertex set consisting of
the two endpoints of its edge and its unique third vertex. -/
theorem exists_face_vertices_of_incidentTriangle {e t : Finset (Fin n)}
    (he : e.card = 2) (ht : t ∈ K.incidentTriangles e) :
    ∃ a b c, e = {a, b} ∧ t = {a, b, c} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
  rw [K.mem_incidentTriangles_iff] at ht
  rcases ht with ⟨htri, hsub⟩
  have htcard := K.card_eq_three_of_mem_triangles htri
  let c := thirdVertex {a, b} t (by simp [hab])
  have hcs := thirdVertex_spec (e := {a, b}) (t := t) (by simp [hab])
    ⟨hsub, htcard⟩
  change c ∈ t ∧ c ∉ ({a, b} : Finset (Fin n)) at hcs
  have hca : c ≠ a := by intro h; exact hcs.2 (by simp [h])
  have hcb : c ≠ b := by intro h; exact hcs.2 (by simp [h])
  have hsubset : ({a, b, c} : Finset (Fin n)) ⊆ t := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hza | hzb | hzc
    · subst z; exact hsub (by simp)
    · subst z; exact hsub (by simp)
    · subst z; exact hcs.1
  have hset : ({a, b, c} : Finset (Fin n)) = t := by
    apply Finset.eq_of_subset_of_card_le hsubset
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
      simp [hab, hca.symm, hcb.symm]
    rw [hcard, htcard]
  exact ⟨a, b, c, rfl, hset.symm, hab, hca.symm, hcb.symm⟩

/-- At most two triangular faces of a planar simplicial complex can contain
one edge. The proof labels each incident face by the orientation of its
unique third vertex; face intersection forces every pair of labels to have
negative product, and three pairwise opposite nonzero signs are impossible. -/
theorem incidentTriangles_card_le_two {e : Finset (Fin n)} (he : e.card = 2) :
    (K.incidentTriangles e).card ≤ 2 := by
  classical
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp he
  subst e
  let side : Finset (Fin n) → ℝ := fun t =>
    orient (x a) (x b) (x (thirdVertex {a, b} t (by simp [hab])))
  apply card_le_two_of_pairwise_negative_products
    (s := K.incidentTriangles {a, b}) side
  · intro t ht
    rw [K.mem_incidentTriangles_iff] at ht
    rcases ht with ⟨htri, hsub⟩
    have htcard := K.card_eq_three_of_mem_triangles htri
    have hs := thirdVertex_spec (e := {a, b}) (t := t) (by simp [hab])
      ⟨hsub, htcard⟩
    let c := thirdVertex {a, b} t (by simp [hab])
    change c ∈ t ∧ c ∉ ({a, b} : Finset (Fin n)) at hs
    have hca : c ≠ a := by intro h; exact hs.2 (by simp [h])
    have hcb : c ≠ b := by intro h; exact hs.2 (by simp [h])
    have hsubset : ({a, b, c} : Finset (Fin n)) ⊆ t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb | hzc
      · subst z; exact hsub (by simp)
      · subst z; exact hsub (by simp)
      · subst z; exact hs.1
    have hset : ({a, b, c} : Finset (Fin n)) = t := by
      apply Finset.eq_of_subset_of_card_le hsubset
      have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
        simp [hab, hca.symm, hcb.symm]
      rw [hcard, htcard]
    have htri' : ({a, b, c} : Finset (Fin n)) ∈ K.triangles := by
      rw [hset]
      exact htri
    have hnonzero := K.orient_ne_zero_of_triangle_face htri' ⟨hab, hca.symm, hcb.symm⟩
    simpa [side, c] using hnonzero
  · intro t ht u hu htu
    rw [K.mem_incidentTriangles_iff] at ht hu
    rcases ht with ⟨htt, htsub⟩
    rcases hu with ⟨hut, husub⟩
    have httcard := K.card_eq_three_of_mem_triangles htt
    have hutcard := K.card_eq_three_of_mem_triangles hut
    let c := thirdVertex {a, b} t (by simp [hab])
    let d := thirdVertex {a, b} u (by simp [hab])
    have hcs := thirdVertex_spec (e := {a, b}) (t := t) (by simp [hab])
      ⟨htsub, httcard⟩
    have hds := thirdVertex_spec (e := {a, b}) (t := u) (by simp [hab])
      ⟨husub, hutcard⟩
    change c ∈ t ∧ c ∉ ({a, b} : Finset (Fin n)) at hcs
    change d ∈ u ∧ d ∉ ({a, b} : Finset (Fin n)) at hds
    have hca : c ≠ a := by intro h; exact hcs.2 (by simp [h])
    have hcb : c ≠ b := by intro h; exact hcs.2 (by simp [h])
    have hda : d ≠ a := by intro h; exact hds.2 (by simp [h])
    have hdb : d ≠ b := by intro h; exact hds.2 (by simp [h])
    have hsubset_t : ({a, b, c} : Finset (Fin n)) ⊆ t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb | hzc
      · subst z; exact htsub (by simp)
      · subst z; exact htsub (by simp)
      · subst z; exact hcs.1
    have hsubset_u : ({a, b, d} : Finset (Fin n)) ⊆ u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hza | hzb | hzd
      · subst z; exact husub (by simp)
      · subst z; exact husub (by simp)
      · subst z; exact hds.1
    have htset : ({a, b, c} : Finset (Fin n)) = t := by
      apply Finset.eq_of_subset_of_card_le hsubset_t
      have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
        simp [hab, hca.symm, hcb.symm]
      rw [hcard, httcard]
    have huset : ({a, b, d} : Finset (Fin n)) = u := by
      apply Finset.eq_of_subset_of_card_le hsubset_u
      have hcard : ({a, b, d} : Finset (Fin n)).card = 3 := by
        simp [hab, hda.symm, hdb.symm]
      rw [hcard, hutcard]
    have hcd : c ≠ d := by
      intro h
      apply htu
      rw [← htset, ← huset, h]
    have hdistinct : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d :=
      ⟨hab, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd⟩
    have htt' : ({a, b, c} : Finset (Fin n)) ∈ K.triangles := by
      rw [htset]
      exact htt
    have hut' : ({a, b, d} : Finset (Fin n)) ∈ K.triangles := by
      rw [huset]
      exact hut
    have hprod := K.orient_mul_neg_of_shared_edge_faces htt' hut' hdistinct
    have hside_t : side t = orient (x a) (x b) (x c) := by simp [side, c]
    have hside_u : side u = orient (x a) (x b) (x d) := by simp [side, d]
    rw [hside_t, hside_u]
    exact hprod

/-- If an edge has exactly two incident triangular faces, they have distinct
third vertices on opposite sides of the edge's supporting line. -/
theorem exists_two_incident_face_vertices {e : Finset (Fin n)} (he : e.card = 2)
    (hcard : (K.incidentTriangles e).card = 2) :
    ∃ a b c d,
      e = {a, b} ∧
      ({a, b, c} : Finset (Fin n)) ∈ K.triangles ∧
      ({a, b, d} : Finset (Fin n)) ∈ K.triangles ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      orient (x a) (x b) (x c) * orient (x a) (x b) (x d) < 0 := by
  classical
  obtain ⟨t, u, htu, hfaces⟩ := Finset.card_eq_two.mp hcard
  have ht : t ∈ K.incidentTriangles e := by
    rw [hfaces]
    simp
  have hu : u ∈ K.incidentTriangles e := by
    rw [hfaces]
    simp
  obtain ⟨htt, _⟩ := K.mem_incidentTriangles_iff.mp ht
  obtain ⟨hut, husub⟩ := K.mem_incidentTriangles_iff.mp hu
  obtain ⟨a, b, c, heq, ht_eq, hab, hac, hbc⟩ :=
    K.exists_face_vertices_of_incidentTriangle he ht
  rw [heq] at husub
  have hucard := K.card_eq_three_of_mem_triangles hut
  let d := thirdVertex {a, b} u (by simp [hab])
  have hds := thirdVertex_spec (e := {a, b}) (t := u) (by simp [hab])
    ⟨husub, hucard⟩
  change d ∈ u ∧ d ∉ ({a, b} : Finset (Fin n)) at hds
  have hda : d ≠ a := by intro h; exact hds.2 (by simp [h])
  have hdb : d ≠ b := by intro h; exact hds.2 (by simp [h])
  have hsubset_u : ({a, b, d} : Finset (Fin n)) ⊆ u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hza | hzb | hzd
    · subst z; exact husub (by simp)
    · subst z; exact husub (by simp)
    · subst z; exact hds.1
  have hu_eq : ({a, b, d} : Finset (Fin n)) = u := by
    apply Finset.eq_of_subset_of_card_le hsubset_u
    have htriple_card : ({a, b, d} : Finset (Fin n)).card = 3 := by
      simp [hab, hda.symm, hdb.symm]
    rw [htriple_card, hucard]
  have hcd : c ≠ d := by
    intro h
    apply htu
    rw [ht_eq, ← hu_eq, h]
  have htt' : ({a, b, c} : Finset (Fin n)) ∈ K.triangles := by
    rw [← ht_eq]
    exact htt
  have hut' : ({a, b, d} : Finset (Fin n)) ∈ K.triangles := by
    rw [hu_eq]
    exact hut
  have hdistinct : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d :=
    ⟨hab, hac, hbc, hda.symm, hdb.symm, hcd⟩
  exact ⟨a, b, c, d, heq, htt', hut', hab, hac, hbc, hda.symm, hdb.symm, hcd,
    K.orient_mul_neg_of_shared_edge_faces htt' hut' hdistinct⟩


/-- Removing one incident triangle changes an edge's perimeter multiplicity
by one exactly when that edge is a side of the removed triangle. -/
theorem perimeterMultiplicity_deleteBoundaryTriangle
    (e t f : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t}) (hf : f ∈ K.edges) :
    2 - ((K.deleteBoundaryTriangle e t he ht hinc).incidentTriangles f).card =
      (2 - (K.incidentTriangles f).card) + if f ⊆ t then 1 else 0 := by
  classical
  rw [K.incidentTriangles_deleteBoundaryTriangle e t f he ht hinc]
  by_cases hft : f ⊆ t
  · have htmem : t ∈ K.incidentTriangles f :=
      K.mem_incidentTriangles_iff.mpr ⟨ht, hft⟩
    rw [Finset.card_erase_eq_ite]
    have hfc : f.card = 2 := (Finset.mem_filter.mp hf).2
    have hle := K.incidentTriangles_card_le_two hfc
    have hpos : 0 < (K.incidentTriangles f).card :=
      Finset.card_pos.mpr ⟨t, htmem⟩
    have hcount : (K.incidentTriangles f).card = 1 ∨
        (K.incidentTriangles f).card = 2 := by omega
    rcases hcount with hc | hc <;> simp [htmem, hft, hc]
  · have htmem : t ∉ K.incidentTriangles f := by
      rw [K.mem_incidentTriangles_iff]
      exact fun h => hft h.2
    rw [Finset.card_erase_eq_ite]
    simp [htmem, hft]

/-- Perimeter recurrence for deleting a boundary triangle. Each of its sides
other than the deleted edge contributes one additional copy to the boundary
perimeter; all other edge multiplicities are unchanged. -/
theorem perimeter_deleteBoundaryTriangle
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t}) :
    (K.deleteBoundaryTriangle e t he ht hinc).perimeter + edgeLength (x := x) e =
      K.perimeter + ∑ f ∈ K.edges.erase e,
        (if f ⊆ t then edgeLength (x := x) f else 0) := by
  classical
  let L := K.deleteBoundaryTriangle e t he ht hinc
  have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
  have htcard : t.card = 3 := K.card_eq_three_of_mem_triangles ht
  have hedges : L.edges = K.edges.erase e := by
    change (((K.faces.erase e).erase t).filter (fun f => f.card = 2)) =
      (K.faces.filter (fun f => f.card = 2)).erase e
    ext f
    simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
    constructor
    · rintro ⟨hneT, hneE, hf, hfc⟩
      exact ⟨hneE, hf, hfc⟩
    · rintro ⟨hneE, hf, hfc⟩
      refine ⟨?_, hneE, hf, hfc⟩
      intro hft
      have hcard' : f.card = t.card := congrArg Finset.card hft
      omega
  have hincard : (K.incidentTriangles e).card = 1 := by
    rw [hinc]
    simp
  let oldWeight (f : Finset (Fin n)) : ℝ :=
    ((2 - (K.incidentTriangles f).card : ℕ) : ℝ)
  let newWeight (f : Finset (Fin n)) : ℝ :=
    ((2 - (L.incidentTriangles f).card : ℕ) : ℝ)
  have hsum :
      (∑ f ∈ K.edges.erase e, newWeight f * edgeLength (x := x) f) =
        (∑ f ∈ K.edges.erase e, oldWeight f * edgeLength (x := x) f) +
          ∑ f ∈ K.edges.erase e,
            (if f ⊆ t then edgeLength (x := x) f else 0) := by
    calc
      _ = ∑ f ∈ K.edges.erase e,
          (oldWeight f * edgeLength (x := x) f +
            (if f ⊆ t then edgeLength (x := x) f else 0)) := by
        apply Finset.sum_congr rfl
        intro f hf
        have hmem : f ∈ K.edges := (Finset.mem_erase.mp hf).2
        have hm := K.perimeterMultiplicity_deleteBoundaryTriangle e t f he ht hinc hmem
        have hm' := congrArg (fun m : ℕ => (m : ℝ)) hm
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one] at hm'
        dsimp [newWeight, oldWeight]
        by_cases hft : f ⊆ t
        · have hcoeff :
              (2 - (L.incidentTriangles f).card : ℕ) =
                (2 - (K.incidentTriangles f).card : ℕ) + 1 := by
            apply Nat.cast_injective (R := ℝ)
            simpa [L, hft] using hm'
          rw [hcoeff]
          simp [hft]
          ring
        · have hcoeff :
              (2 - (L.incidentTriangles f).card : ℕ) =
                (2 - (K.incidentTriangles f).card : ℕ) := by
            apply Nat.cast_injective (R := ℝ)
            simpa [L, hft] using hm'
          rw [hcoeff]
          simp [hft]
      _ = _ := by rw [Finset.sum_add_distrib]
  have hsplit :
      (∑ f ∈ K.edges.erase e, oldWeight f * edgeLength (x := x) f) +
          edgeLength (x := x) e = K.perimeter := by
    rw [perimeter]
    rw [← Finset.sum_erase_add K.edges (fun f => oldWeight f * edgeLength (x := x) f) he]
    simp only [oldWeight, hincard]
    ring
  rw [perimeter, hedges, hsum]
  rw [← hsplit]
  ring

/-- Perimeter recurrence for deleting an interior edge with its two incident
triangles. The shared edge has zero old boundary multiplicity; each outer side
gains one copy for each removed triangle that contains it. -/
theorem perimeter_deleteInteriorEdgePair
    (e t u : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles) (htu : t ≠ u)
    (hinc : K.incidentTriangles e = {t, u}) :
    (K.deleteInteriorEdgePair e t u he ht hu hinc).perimeter =
      K.perimeter + ∑ f ∈ K.edges.erase e,
        ((if f ⊆ t then edgeLength (x := x) f else 0) +
          (if f ⊆ u then edgeLength (x := x) f else 0)) := by
  classical
  let L := K.deleteInteriorEdgePair e t u he ht hu hinc
  obtain ⟨_, hedges, _⟩ := K.faces_deleteInteriorEdgePair e t u he ht hu hinc
  have hincard : (K.incidentTriangles e).card = 2 := by
    rw [hinc]
    simp [htu]
  let oldWeight (f : Finset (Fin n)) : ℝ :=
    ((2 - (K.incidentTriangles f).card : ℕ) : ℝ)
  let newWeight (f : Finset (Fin n)) : ℝ :=
    ((2 - (L.incidentTriangles f).card : ℕ) : ℝ)
  have hsum :
      (∑ f ∈ K.edges.erase e, newWeight f * edgeLength (x := x) f) =
        (∑ f ∈ K.edges.erase e, oldWeight f * edgeLength (x := x) f) +
          ∑ f ∈ K.edges.erase e,
            ((if f ⊆ t then edgeLength (x := x) f else 0) +
              (if f ⊆ u then edgeLength (x := x) f else 0)) := by
    calc
      _ = ∑ f ∈ K.edges.erase e,
          (oldWeight f * edgeLength (x := x) f +
            (if f ⊆ t then edgeLength (x := x) f else 0) +
            (if f ⊆ u then edgeLength (x := x) f else 0)) := by
        apply Finset.sum_congr rfl
        intro f hf
        have hmem : f ∈ K.edges := (Finset.mem_erase.mp hf).2
        have hfc : f.card = 2 := (Finset.mem_filter.mp hmem).2
        have hm := K.perimeterMultiplicity_deleteInteriorEdgePair
          e t u f he ht hu htu hinc hmem (K.incidentTriangles_card_le_two hfc)
        have hm' := congrArg (fun m : ℕ => (m : ℝ)) hm
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one] at hm'
        dsimp [newWeight, oldWeight]
        have hcoeff :
            (2 - (L.incidentTriangles f).card : ℕ) =
              (2 - (K.incidentTriangles f).card : ℕ) +
                (if f ⊆ t then 1 else 0) + (if f ⊆ u then 1 else 0) := by
          apply Nat.cast_injective (R := ℝ)
          simpa [L] using hm'
        rw [hcoeff]
        by_cases hft : f ⊆ t <;> by_cases hfu : f ⊆ u <;>
          simp [hft, hfu] <;> ring
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        ring
  have hsplit :
      (∑ f ∈ K.edges.erase e, oldWeight f * edgeLength (x := x) f) = K.perimeter := by
    rw [perimeter]
    rw [← Finset.sum_erase_add K.edges
      (fun f => oldWeight f * edgeLength (x := x) f) he]
    simp only [oldWeight, hincard]
    ring
  rw [perimeter, hedges, hsum, ← hsplit]

/-- For any edge of a triangular face, the contribution of the other two
sides to the perimeter correction is their total length. -/
theorem perimeterCorrection_eq_outerSideLengths_of_vertex_data
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hsub : e ⊆ t) (a b c : Fin n) (heq : e = {a, b})
    (hteq : t = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ f ∈ K.edges.erase e,
      (if f ⊆ t then edgeLength (x := x) f else 0)) =
        dist (x a) (x c) + dist (x b) (x c) := by
  classical
  have hsideSet :
      (K.edges.erase e).filter (fun f => f ⊆ t) =
        ({({a, c} : Finset (Fin n)), {b, c}} : Finset (Finset (Fin n))) := by
    ext f
    constructor
    · intro hf
      have hbase := (Finset.mem_filter.mp hf).1
      have hsub := (Finset.mem_filter.mp hf).2
      have hne := (Finset.mem_erase.mp hbase).1
      have hedge := (Finset.mem_erase.mp hbase).2
      have hcard : f.card = 2 := (Finset.mem_filter.mp hedge).2
      rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
      have hu : u = a ∨ u = b ∨ u = c := by
        have : u ∈ t := hsub (by simp)
        simpa [hteq] using this
      have hv : v = a ∨ v = b ∨ v = c := by
        have : v ∈ t := hsub (by simp)
        simpa [hteq] using this
      rcases hu with rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl <;>
        simp_all [Finset.pair_comm]
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · subst f
        have hsub : ({a, c} : Finset (Fin n)) ⊆ t := by simp [hteq]
        have hfc : ({a, c} : Finset (Fin n)).card = 2 := by simp [hac]
        have hfaces := K.face_closed (K.triangle_mem_faces ht) hsub
          (Finset.card_pos.mp (by omega))
        have hedge : ({a, c} : Finset (Fin n)) ∈ K.edges :=
          Finset.mem_filter.mpr ⟨hfaces, hfc⟩
        have hne : ({a, c} : Finset (Fin n)) ≠ e := by
          intro heq'
          rw [heq] at heq'
          have hc : c ∈ ({a, c} : Finset (Fin n)) := by simp
          rw [heq'] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with hca' | hcb'
          · exact hac hca'.symm
          · exact hbc hcb'.symm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_erase.mpr ⟨hne, hedge⟩, hsub⟩
      · subst f
        have hsub : ({b, c} : Finset (Fin n)) ⊆ t := by simp [hteq]
        have hfc : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbc]
        have hfaces := K.face_closed (K.triangle_mem_faces ht) hsub
          (Finset.card_pos.mp (by omega))
        have hedge : ({b, c} : Finset (Fin n)) ∈ K.edges :=
          Finset.mem_filter.mpr ⟨hfaces, hfc⟩
        have hne : ({b, c} : Finset (Fin n)) ≠ e := by
          intro heq'
          rw [heq] at heq'
          have hc : c ∈ ({b, c} : Finset (Fin n)) := by simp
          rw [heq'] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with hca' | hcb'
          · exact hac hca'.symm
          · exact hbc hcb'.symm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_erase.mpr ⟨hne, hedge⟩, hsub⟩
  rw [← Finset.sum_filter, hsideSet]
  have hsets : ({a, c} : Finset (Fin n)) ≠ {b, c} := by
    intro h
    have ha : a ∈ ({b, c} : Finset (Fin n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with hab' | hac'
    · exact hab hab'
    · exact hac hac'
  simp [hsets, edgeLength_pair_eq_dist, hac, hbc]

/-- For any edge of a triangular face, the contribution of the other two
sides to the perimeter correction is their total length. -/
theorem perimeterCorrection_eq_outerSideLengths
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hsub : e ⊆ t) :
    ∃ a b c, e = {a, b} ∧ t = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∑ f ∈ K.edges.erase e,
        (if f ⊆ t then edgeLength (x := x) f else 0)) =
          dist (x a) (x c) + dist (x b) (x c) := by
  classical
  have hecard : e.card = 2 := (Finset.mem_filter.mp he).2
  have htinc : t ∈ K.incidentTriangles e := Finset.mem_filter.mpr ⟨ht, hsub⟩
  obtain ⟨a, b, c, heq, hteq, hab, hac, hbc⟩ :=
    K.exists_face_vertices_of_incidentTriangle hecard htinc
  refine ⟨a, b, c, heq, hteq, hab, hac, hbc, ?_⟩
  exact K.perimeterCorrection_eq_outerSideLengths_of_vertex_data
    e t he ht hsub a b c heq hteq hab hac hbc

/-- The sum of the two face corrections for adjacent triangles is exactly the
four-side perimeter of their strictly indexed quadrilateral. -/
theorem perimeterCorrection_twoTriangles_eq_outerSides
    (e t u : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles)
    (a b c d : Fin n) (heq : e = {a, b})
    (hteq : t = {a, b, c}) (hueq : u = {a, b, d})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) :
    (∑ f ∈ K.edges.erase e,
      ((if f ⊆ t then edgeLength (x := x) f else 0) +
        (if f ⊆ u then edgeLength (x := x) f else 0))) =
      dist (x a) (x d) + dist (x d) (x b) +
        dist (x b) (x c) + dist (x c) (x a) := by
  have hsubT : e ⊆ t := by rw [heq, hteq]; simp
  have hsubU : e ⊆ u := by rw [heq, hueq]; simp
  have hcorT := K.perimeterCorrection_eq_outerSideLengths_of_vertex_data
    e t he ht hsubT a b c heq hteq hab hac hbc
  have hcorU := K.perimeterCorrection_eq_outerSideLengths_of_vertex_data
    e u he hu hsubU a b d heq hueq hab had hbd
  calc
    _ = (∑ f ∈ K.edges.erase e,
          (if f ⊆ t then edgeLength (x := x) f else 0)) +
        ∑ f ∈ K.edges.erase e,
          (if f ⊆ u then edgeLength (x := x) f else 0) := by
            rw [Finset.sum_add_distrib]
    _ = dist (x a) (x c) + dist (x b) (x c) +
        (dist (x a) (x d) + dist (x b) (x d)) := by rw [hcorT, hcorU]
    _ = dist (x a) (x d) + dist (x d) (x b) +
        dist (x b) (x c) + dist (x c) (x a) := by
          rw [dist_comm (x a) (x c), dist_comm (x b) (x d)]
          ring

/-- The Oler functional does not increase when deleting a boundary triangle,
provided the local triangle inequality pays for the removed area and perimeter
correction. -/
theorem olerFunctional_deleteBoundaryTriangle_of_local
    (e t : Finset (Fin n)) (he : e ∈ K.edges) (ht : t ∈ K.triangles)
    (hinc : K.incidentTriangles e = {t})
    (hlocal :
      4 / Real.sqrt 3 * (volume (simplexHull x t)).toReal + edgeLength (x := x) e ≥
        ∑ f ∈ K.edges.erase e,
          (if f ⊆ t then edgeLength (x := x) f else 0)) :
    (K.deleteBoundaryTriangle e t he ht hinc).olerFunctional ≤ K.olerFunctional := by
  let L := K.deleteBoundaryTriangle e t he ht hinc
  have harea := K.area_deleteBoundaryTriangle e t he ht hinc
  have hvolfin := simplexHull_volume_ne_top (x := x) t
  have hLfin : L.area ≠ ⊤ := by
    intro htop
    rw [htop] at harea
    exact K.area_ne_top harea.symm
  have hareaR : L.area.toReal + (volume (simplexHull x t)).toReal = K.area.toReal := by
    have h := congrArg ENNReal.toReal harea
    rw [ENNReal.toReal_add hLfin hvolfin] at h
    exact h
  have heuler := K.eulerCharacteristic_deleteBoundaryTriangle e t he ht hinc
  have hperim := K.perimeter_deleteBoundaryTriangle e t he ht hinc
  have hcoeff : (4 / Real.sqrt 3 : ℝ) = 2 * (2 / Real.sqrt 3) := by ring
  rw [hcoeff] at hlocal
  have hlocalHalf :
      2 / Real.sqrt 3 * (volume (simplexHull x t)).toReal +
          edgeLength (x := x) e / 2 ≥
        (∑ f ∈ K.edges.erase e,
          (if f ⊆ t then edgeLength (x := x) f else 0)) / 2 := by
    nlinarith [hlocal]
  unfold olerFunctional
  rw [heuler]
  have hareaScaled := congrArg (fun z : ℝ => (2 / Real.sqrt 3) * z) hareaR
  have hperimHalf := congrArg (fun z : ℝ => z / 2) hperim
  linarith [hareaScaled, hperimHalf, hlocalHalf]

/-- Removing an interior edge and its two incident triangles does not increase
the Oler functional whenever the local Oler estimate pays for the perimeter
increase. -/
theorem olerFunctional_deleteInteriorEdgePair_of_local
    (e t u : Finset (Fin n)) (he : e ∈ K.edges)
    (ht : t ∈ K.triangles) (hu : u ∈ K.triangles) (htu : t ≠ u)
    (hinc : K.incidentTriangles e = {t, u})
    (hlocal :
      4 / Real.sqrt 3 *
          ((volume (simplexHull x t)).toReal +
            (volume (simplexHull x u)).toReal) + 2 ≥
        ∑ f ∈ K.edges.erase e,
          ((if f ⊆ t then edgeLength (x := x) f else 0) +
            (if f ⊆ u then edgeLength (x := x) f else 0))) :
    (K.deleteInteriorEdgePair e t u he ht hu hinc).olerFunctional ≤ K.olerFunctional := by
  let L := K.deleteInteriorEdgePair e t u he ht hu hinc
  have harea := K.area_deleteInteriorEdgePair e t u he ht hu htu hinc
  have hvoltfin := simplexHull_volume_ne_top (x := x) t
  have hvolufin := simplexHull_volume_ne_top (x := x) u
  have hLfin : L.area ≠ ⊤ := by
    intro htop
    rw [htop] at harea
    exact K.area_ne_top harea.symm
  have hLplusTfin : L.area + volume (simplexHull x t) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hLfin, hvoltfin⟩
  have hareaR : L.area.toReal + (volume (simplexHull x t)).toReal +
      (volume (simplexHull x u)).toReal = K.area.toReal := by
    have h := congrArg ENNReal.toReal harea
    rw [ENNReal.toReal_add hLplusTfin hvolufin,
      ENNReal.toReal_add hLfin hvoltfin] at h
    exact h
  have heuler := K.eulerCharacteristic_deleteInteriorEdgePair e t u he ht hu htu hinc
  have hperim := K.perimeter_deleteInteriorEdgePair e t u he ht hu htu hinc
  have hcoeff : (4 / Real.sqrt 3 : ℝ) = 2 * (2 / Real.sqrt 3) := by ring
  rw [hcoeff] at hlocal
  have hlocalHalf :
      2 / Real.sqrt 3 *
          ((volume (simplexHull x t)).toReal +
            (volume (simplexHull x u)).toReal) + 1 ≥
        (∑ f ∈ K.edges.erase e,
          ((if f ⊆ t then edgeLength (x := x) f else 0) +
            (if f ⊆ u then edgeLength (x := x) f else 0))) / 2 := by
    nlinarith [hlocal]
  unfold olerFunctional
  rw [heuler]
  have hareaScaled := congrArg (fun z : ℝ => (2 / Real.sqrt 3) * z) hareaR
  have hperimHalf := congrArg (fun z : ℝ => z / 2) hperim
  simp only [Int.cast_sub, Int.cast_one]
  linarith [hareaScaled, hperimHalf, hlocalHalf]

/-- Every two-element subset of a triangle is an edge of the complex. -/
theorem edge_face_of_triangle {t e : Finset (Fin n)} (ht : t ∈ K.triangles)
    (he : e ⊆ t) (he2 : e.card = 2) : e ∈ K.edges := by
  have he_nonempty : e.Nonempty := Finset.card_pos.mp (by omega)
  have he_faces := K.face_closed (K.triangle_mem_faces ht) he he_nonempty
  exact Finset.mem_filter.mpr ⟨he_faces, he2⟩

/-- Every side of a triangular face incident to a longest edge is bounded by
that edge's length. -/
theorem triangle_outer_sides_le_of_longest_edge {e t : Finset (Fin n)}
    (he : e.card = 2) (ht : t ∈ K.incidentTriangles e)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) :
    ∃ a b c, e = {a, b} ∧ t = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist (x a) (x c) ≤ dist (x a) (x b) ∧
      dist (x b) (x c) ≤ dist (x a) (x b) := by
  obtain ⟨htri, _⟩ := K.mem_incidentTriangles_iff.mp ht
  obtain ⟨a, b, c, heq, hteq, hab, hac, hbc⟩ :=
    K.exists_face_vertices_of_incidentTriangle he ht
  have hacard : ({a, c} : Finset (Fin n)).card = 2 := by simp [hac]
  have hbccard : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbc]
  have hacedge : ({a, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle (hteq ▸ htri) (by simp) hacard
  have hbcedge : ({b, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle (hteq ▸ htri) (by simp) hbccard
  have hmaxac := hmax {a, c} hacedge
  have hmaxbc := hmax {b, c} hbcedge
  rw [edgeLength_pair_eq_dist hac, heq, edgeLength_pair_eq_dist hab] at hmaxac
  rw [edgeLength_pair_eq_dist hbc, heq, edgeLength_pair_eq_dist hab] at hmaxbc
  exact ⟨a, b, c, heq, hteq, hab, hac, hbc, hmaxac, hmaxbc⟩

/-- When a longest edge has two incident faces, each third vertex projects
strictly between the edge endpoints in the edge direction. This is the
projection geometry needed before proving the two-face union convex. -/
theorem two_incident_third_vertices_project_between {e : Finset (Fin n)}
    (he : e.card = 2) (hcard : (K.incidentTriangles e).card = 2)
    (hmax : ∀ f ∈ K.edges, edgeLength (x := x) f ≤ edgeLength (x := x) e) :
    ∃ a b c d,
      e = {a, b} ∧
      ({a, b, c} : Finset (Fin n)) ∈ K.triangles ∧
      ({a, b, d} : Finset (Fin n)) ∈ K.triangles ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧
      orient (x a) (x b) (x c) * orient (x a) (x b) (x d) < 0 ∧
      0 < dot (x c - x a) (x b - x a) ∧
        dot (x c - x a) (x b - x a) < sqDist (x b) (x a) ∧
      0 < dot (x d - x a) (x b - x a) ∧
        dot (x d - x a) (x b - x a) < sqDist (x b) (x a) := by
  obtain ⟨a, b, c, d, heq, htri₁, htri₂, hab, hac, hbc, had, hbd, hcd, hside⟩ :=
    K.exists_two_incident_face_vertices he hcard
  have hacard : ({a, c} : Finset (Fin n)).card = 2 := by simp [hac]
  have hbcCard : ({b, c} : Finset (Fin n)).card = 2 := by simp [hbc]
  have hadCard : ({a, d} : Finset (Fin n)).card = 2 := by simp [had]
  have hbdCard : ({b, d} : Finset (Fin n)).card = 2 := by simp [hbd]
  have hacedge : ({a, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htri₁ (by simp) hacard
  have hbcedge : ({b, c} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htri₁ (by simp) hbcCard
  have hadedge : ({a, d} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htri₂ (by simp) hadCard
  have hbdedge : ({b, d} : Finset (Fin n)) ∈ K.edges :=
    K.edge_face_of_triangle htri₂ (by simp) hbdCard
  have hacle : dist (x a) (x c) ≤ dist (x a) (x b) := by
    have h := hmax {a, c} hacedge
    rw [edgeLength_pair_eq_dist hac, heq, edgeLength_pair_eq_dist hab] at h
    exact h
  have hbcle : dist (x b) (x c) ≤ dist (x a) (x b) := by
    have h := hmax {b, c} hbcedge
    rw [edgeLength_pair_eq_dist hbc, heq, edgeLength_pair_eq_dist hab] at h
    exact h
  have hadle : dist (x a) (x d) ≤ dist (x a) (x b) := by
    have h := hmax {a, d} hadedge
    rw [edgeLength_pair_eq_dist had, heq, edgeLength_pair_eq_dist hab] at h
    exact h
  have hbdle : dist (x b) (x d) ≤ dist (x a) (x b) := by
    have h := hmax {b, d} hbdedge
    rw [edgeLength_pair_eq_dist hbd, heq, edgeLength_pair_eq_dist hab] at h
    exact h
  have hca : x c ≠ x a := by
    intro h
    exact hac (K.vertices_injective h).symm
  have hcb : x c ≠ x b := by
    intro h
    exact hbc (K.vertices_injective h).symm
  have hda : x d ≠ x a := by
    intro h
    exact had (K.vertices_injective h).symm
  have hdb : x d ≠ x b := by
    intro h
    exact hbd (K.vertices_injective h).symm
  have hcproj := dot_sub_endpoint_strict_between hca hcb
    (by simpa [dist_comm] using hacle) (by simpa [dist_comm] using hbcle)
  have hdproj := dot_sub_endpoint_strict_between hda hdb
    (by simpa [dist_comm] using hadle) (by simpa [dist_comm] using hbdle)
  exact ⟨a, b, c, d, heq, htri₁, htri₂, hab, hac, hbc, had, hbd, hcd, hside,
    hcproj.1, hcproj.2, hdproj.1, hdproj.2⟩

/-- Every vertex of a triangle is a zero-dimensional face of the complex. -/
theorem vertex_face_of_triangle {t v : Finset (Fin n)} (ht : t ∈ K.triangles)
    (hv : v ⊆ t) (hv1 : v.card = 1) : v ∈ K.vertices := by
  have hv_nonempty : v.Nonempty := Finset.card_pos.mp (by omega)
  have hv_faces := K.face_closed (K.triangle_mem_faces ht) hv hv_nonempty
  exact Finset.mem_filter.mpr ⟨hv_faces, hv1⟩

end PlanarSimplicialComplex

end ComputationalGeometry
