import LeanComputationalGeometry.Space3D.Plane
import LeanComputationalGeometry.Space3D.Exact
import Mathlib.Analysis.Convex.Hull

/-!
# Triangle–triangle intersection in space: the plane-separation filter

Two closed triangles `convexHull ℝ {a, b, c}` and `convexHull ℝ {p, q, r}` *intersect* when the
hulls share a point (`TrianglesIntersect`). Proved here:

* if `p, q, r` are all strictly on one side of the plane `a b c` (all three `orient3d a b c ·`
  positive, or all negative), the triangles do not intersect (`not_intersect_of_pos`,
  `not_intersect_of_neg`), and symmetrically with the roles exchanged (`not_intersect_of_pos'`,
  `not_intersect_of_neg'`); these are the first two steps of the Devillers–Guigue test;
* the integer filter `separatedI` is sound: `separatedI = true → ¬ TrianglesIntersect`
  (`not_intersect_of_separatedI`).

Not proved: completeness. The filter is not a decision procedure: two non-coplanar triangles can
straddle each other's planes and still be disjoint (`Examples/Space3D.lean` records one), and the
remaining Devillers–Guigue steps (interval overlap on the intersection line, and the coplanar case)
are not formalised here.
-/

namespace ComputationalGeometry

open Set

/-- The closed triangles `a b c` and `p q r` share a point. -/
def TrianglesIntersect (a b c p q r : Point3D) : Prop :=
  (convexHull ℝ ({a, b, c} : Set Point3D) ∩ convexHull ℝ ({p, q, r} : Set Point3D)).Nonempty

theorem TrianglesIntersect.symm {a b c p q r : Point3D} (h : TrianglesIntersect a b c p q r) :
    TrianglesIntersect p q r a b c := by
  rw [TrianglesIntersect, inter_comm]; exact h

theorem convexHull_subset_plane (a b c : Point3D) :
    convexHull ℝ ({a, b, c} : Set Point3D) ⊆ plane a b c := by
  refine convexHull_min ?_ (convex_plane a b c)
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨a_mem_plane a b c, b_mem_plane a b c, c_mem_plane a b c⟩

/-- If `p, q, r` are strictly on the positive side of the plane `a b c`, the triangles do not
meet. -/
theorem not_intersect_of_pos {a b c p q r : Point3D} (hp : 0 < orient3d a b c p)
    (hq : 0 < orient3d a b c q) (hr : 0 < orient3d a b c r) :
    ¬ TrianglesIntersect a b c p q r := by
  rintro ⟨x, hx₁, hx₂⟩
  have h₁ : x ∈ plane a b c := convexHull_subset_plane a b c hx₁
  have h₂ : x ∈ openHalfSpace a b c := by
    refine convexHull_min ?_ (convex_openHalfSpace a b c) hx₂
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hp, hq, hr⟩
  have h₁' : orient3d a b c x = 0 := h₁
  have h₂' : 0 < orient3d a b c x := h₂
  linarith

/-- If `p, q, r` are strictly on the negative side of the plane `a b c`, the triangles do not
meet. -/
theorem not_intersect_of_neg {a b c p q r : Point3D} (hp : orient3d a b c p < 0)
    (hq : orient3d a b c q < 0) (hr : orient3d a b c r < 0) :
    ¬ TrianglesIntersect a b c p q r := by
  have hs : ({b, a, c} : Set Point3D) = {a, b, c} := insert_comm _ _ _
  have := not_intersect_of_pos (a := b) (b := a) (c := c) (p := p) (q := q) (r := r)
    (by rw [orient3d_swap₁₂]; linarith) (by rw [orient3d_swap₁₂]; linarith)
    (by rw [orient3d_swap₁₂]; linarith)
  rwa [TrianglesIntersect, hs] at this

theorem not_intersect_of_pos' {a b c p q r : Point3D} (ha : 0 < orient3d p q r a)
    (hb : 0 < orient3d p q r b) (hc : 0 < orient3d p q r c) :
    ¬ TrianglesIntersect a b c p q r :=
  fun h => not_intersect_of_pos ha hb hc h.symm

theorem not_intersect_of_neg' {a b c p q r : Point3D} (ha : orient3d p q r a < 0)
    (hb : orient3d p q r b < 0) (hc : orient3d p q r c < 0) :
    ¬ TrianglesIntersect a b c p q r :=
  fun h => not_intersect_of_neg ha hb hc h.symm

/-- `p, q, r` are strictly on one side of the plane `a b c`, exactly. -/
def strictSideI (a b c p q r : IPoint3) : Bool :=
  decide ((0 < orient3dI a b c p ∧ 0 < orient3dI a b c q ∧ 0 < orient3dI a b c r) ∨
    (orient3dI a b c p < 0 ∧ orient3dI a b c q < 0 ∧ orient3dI a b c r < 0))

/-- The integer separation filter: one triangle lies strictly on one side of the other's plane. -/
def separatedI (a b c p q r : IPoint3) : Bool := strictSideI a b c p q r || strictSideI p q r a b c

/-- The integer separation filter is sound. -/
theorem not_intersect_of_separatedI {a b c p q r : IPoint3} (h : separatedI a b c p q r = true) :
    ¬ TrianglesIntersect a.toPoint3D b.toPoint3D c.toPoint3D p.toPoint3D q.toPoint3D
      r.toPoint3D := by
  simp only [separatedI, strictSideI, Bool.or_eq_true, decide_eq_true_eq] at h
  have cast_pos : ∀ {n : ℤ}, 0 < n → (0 : ℝ) < n := fun h => by exact_mod_cast h
  have cast_neg : ∀ {n : ℤ}, n < 0 → (n : ℝ) < 0 := fun h => by exact_mod_cast h
  rcases h with (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩) | (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
  · exact not_intersect_of_pos (by rw [orient3d_toPoint3D]; exact cast_pos h₁)
      (by rw [orient3d_toPoint3D]; exact cast_pos h₂)
      (by rw [orient3d_toPoint3D]; exact cast_pos h₃)
  · exact not_intersect_of_neg (by rw [orient3d_toPoint3D]; exact cast_neg h₁)
      (by rw [orient3d_toPoint3D]; exact cast_neg h₂)
      (by rw [orient3d_toPoint3D]; exact cast_neg h₃)
  · exact not_intersect_of_pos' (by rw [orient3d_toPoint3D]; exact cast_pos h₁)
      (by rw [orient3d_toPoint3D]; exact cast_pos h₂)
      (by rw [orient3d_toPoint3D]; exact cast_pos h₃)
  · exact not_intersect_of_neg' (by rw [orient3d_toPoint3D]; exact cast_neg h₁)
      (by rw [orient3d_toPoint3D]; exact cast_neg h₂)
      (by rw [orient3d_toPoint3D]; exact cast_neg h₃)

end ComputationalGeometry
