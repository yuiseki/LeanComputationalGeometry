import LeanComputationalGeometry.Extremal.Area

/-!
# Finite planar simplicial complexes

This is a finite-face representation for planar simplicial complexes on a
fixed finite point configuration. Unlike polygon triangulation certificates,
it represents arbitrary subcomplexes: isolated vertices and edges, holes, and
disconnected realizations are permitted.
-/

namespace ComputationalGeometry

open Set MeasureTheory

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

/-- The sum of the Euclidean areas of the two-dimensional faces. Its equality
with the measure of the realization is a finite additivity theorem to be
established alongside the geometric incidence lemmas. -/
noncomputable def area : ENNReal := ∑ s ∈ K.triangles, volume (simplexHull x s)

/-- Euler characteristic `V - E + F`, with all counts computed from the
finite face sets. -/
def eulerCharacteristic : ℤ :=
  (K.vertices.card : ℤ) - K.edges.card + K.triangles.card

theorem mem_vertexIndices_of_mem_face {i : Fin n} {s : Finset (Fin n)}
    (hs : s ∈ K.faces) (hi : i ∈ s) : i ∈ K.vertexIndices := by
  exact Finset.mem_biUnion.mpr ⟨s, hs, hi⟩

theorem face_subset_vertexIndices {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    s ⊆ K.vertexIndices := by
  intro i hi
  exact K.mem_vertexIndices_of_mem_face hs hi

theorem vertex_mem_faces {v : Finset (Fin n)} (hv : v ∈ K.vertices) : v ∈ K.faces :=
  (Finset.mem_filter.mp hv).1

theorem edge_mem_faces {e : Finset (Fin n)} (he : e ∈ K.edges) : e ∈ K.faces :=
  (Finset.mem_filter.mp he).1

theorem triangle_mem_faces {t : Finset (Fin n)} (ht : t ∈ K.triangles) : t ∈ K.faces :=
  (Finset.mem_filter.mp ht).1

theorem card_eq_one_of_mem_vertices {v : Finset (Fin n)} (hv : v ∈ K.vertices) :
    v.card = 1 := (Finset.mem_filter.mp hv).2

theorem card_eq_two_of_mem_edges {e : Finset (Fin n)} (he : e ∈ K.edges) :
    e.card = 2 := (Finset.mem_filter.mp he).2

theorem card_eq_three_of_mem_triangles {t : Finset (Fin n)} (ht : t ∈ K.triangles) :
    t.card = 3 := (Finset.mem_filter.mp ht).2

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

theorem mem_incidentTriangles_iff {e t : Finset (Fin n)} :
    t ∈ K.incidentTriangles e ↔ t ∈ K.triangles ∧ e ⊆ t := by
  simp [incidentTriangles]

/-- Every two-element subset of a triangle is an edge of the complex. -/
theorem edge_face_of_triangle {t e : Finset (Fin n)} (ht : t ∈ K.triangles)
    (he : e ⊆ t) (he2 : e.card = 2) : e ∈ K.edges := by
  have he_nonempty : e.Nonempty := Finset.card_pos.mp (by omega)
  have he_faces := K.face_closed (K.triangle_mem_faces ht) he he_nonempty
  exact Finset.mem_filter.mpr ⟨he_faces, he2⟩

/-- Every vertex of a triangle is a zero-dimensional face of the complex. -/
theorem vertex_face_of_triangle {t v : Finset (Fin n)} (ht : t ∈ K.triangles)
    (hv : v ⊆ t) (hv1 : v.card = 1) : v ∈ K.vertices := by
  have hv_nonempty : v.Nonempty := Finset.card_pos.mp (by omega)
  have hv_faces := K.face_closed (K.triangle_mem_faces ht) hv hv_nonempty
  exact Finset.mem_filter.mpr ⟨hv_faces, hv1⟩

end PlanarSimplicialComplex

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

end ComputationalGeometry
