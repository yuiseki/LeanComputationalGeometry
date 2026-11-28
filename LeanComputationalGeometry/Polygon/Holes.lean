import LeanComputationalGeometry.ExactPolygon
import LeanComputationalGeometry.Polygon.WindingTopology
import LeanComputationalGeometry.Polygon.SignedArea

/-!
# Polygons with holes and polygonal domains

The data of OGC Simple Features / GeoJSON polygons, with region semantics under the nonzero
winding rule for each ring.

* `PolygonWithHoles`: an outer ring and a list of hole rings. Its (closed) region is the outer
  region minus the open regions of the holes, so hole boundaries belong to the polygon, as in OGC
  (`region`); its interior removes the closed hole regions from the outer open region
  (`openRegion`). Both are proved closed / open for any rings (`isClosed_region`,
  `isOpen_openRegion`); `openRegion_subset_region`.
* `PolygonWithHoles.Valid`: every ring simple, every hole inside the outer ring, hole interiors
  pairwise disjoint. The OGC requirement that the interior be connected is not formalised.
* `PolygonalDomain`: a finite union of polygons with holes (a MultiPolygon), `region` the union.
* Exact layer: rings of integer points (`IPolygonWithHoles`, `IDomain`), point-in-polygon-with-holes
  and point-in-domain tests proved equal to the region semantics (`mem_region_iff_inRegionHolesI`,
  `mem_region_iff_inDomainI`), and the RFC 7946 ring orientation check (outer ring
  counterclockwise, holes clockwise) proved to give `IsCCW` / `IsCW` (`rfc7946Oriented_spec`).
* Boolean combinations (`RegionExpr`): union, intersection, difference and complement of domains,
  with an exact membership test equal to the set semantics (`RegionExpr.memI_iff`). This classifies
  points against a Boolean combination; it does not construct the boundary of the result (for
  convex polygons see `Clip.lean`).
-/

namespace ComputationalGeometry

open Set

/-- A polygon with holes. -/
structure PolygonWithHoles where
  outer : RawPolygon
  holes : List RawPolygon

namespace PolygonWithHoles

variable (P : PolygonWithHoles)

/-- The closed region: outer region minus the open hole regions. -/
def region : Set Point2D := P.outer.region \ ⋃ h ∈ P.holes, h.openRegion

/-- The interior: outer open region minus the closed hole regions. -/
def openRegion : Set Point2D := P.outer.openRegion \ ⋃ h ∈ P.holes, h.region

/-- OGC-style validity (connectedness of the interior not included). -/
structure Valid : Prop where
  outer_simple : P.outer.IsSimple
  holes_simple : ∀ h ∈ P.holes, h.IsSimple
  holes_inside : ∀ h ∈ P.holes, h.region ⊆ P.outer.region
  holes_disjoint : P.holes.Pairwise fun h₁ h₂ => Disjoint h₁.openRegion h₂.openRegion

theorem isClosed_region : IsClosed P.region := by
  refine P.outer.isClosed_region.sdiff ?_
  exact isOpen_biUnion fun h _ => h.isOpen_openRegion

theorem isOpen_openRegion : IsOpen P.openRegion := by
  refine P.outer.isOpen_openRegion.sdiff ?_
  exact (P.holes.finite_toSet.isClosed_biUnion fun h _ => h.isClosed_region)

theorem openRegion_subset_region : P.openRegion ⊆ P.region := by
  rintro p ⟨hp, hh⟩
  refine ⟨P.outer.openRegion_subset_region hp, fun h' => hh ?_⟩
  simp only [mem_iUnion] at h' ⊢
  obtain ⟨h, hm, hp'⟩ := h'
  exact ⟨h, hm, h.openRegion_subset_region hp'⟩

/-- Without holes, the region is the outer region. -/
theorem region_nil (o : RawPolygon) : (PolygonWithHoles.mk o []).region = o.region := by
  simp [region]

end PolygonWithHoles

/-- A polygonal domain: a finite union of polygons with holes (a MultiPolygon). -/
abbrev PolygonalDomain := List PolygonWithHoles

/-- The region of a domain. -/
def PolygonalDomain.region (D : PolygonalDomain) : Set Point2D := ⋃ P ∈ D, P.region

theorem PolygonalDomain.isClosed_region (D : PolygonalDomain) : IsClosed D.region :=
  D.finite_toSet.isClosed_biUnion fun P _ => P.isClosed_region

/-! ## Exact layer -/

/-- A polygon with holes on integer rings. -/
structure IPolygonWithHoles where
  outer : List IPoint
  holes : List (List IPoint)
  deriving DecidableEq, Repr

namespace IPolygonWithHoles

/-- The real polygon. -/
noncomputable def toPolygon (P : IPolygonWithHoles) : PolygonWithHoles :=
  ⟨toRawPolygon P.outer, P.holes.map toRawPolygon⟩

/-- `p` is in the open region of an integer ring. -/
def inOpenI (ps : List IPoint) (p : IPoint) : Bool :=
  !onBoundaryI ps p && windingNumberI ps p != 0

theorem mem_openRegion_iff (ps : List IPoint) (p : IPoint) :
    p.toPoint2D ∈ (toRawPolygon ps).openRegion ↔ inOpenI ps p = true := by
  simp only [RawPolygon.openRegion, mem_ofPred_eq, inOpenI, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq, windingNumber_toRawPolygon]
  rw [onBoundary_toRawPolygon]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by simp [h1], by exact_mod_cast h2⟩

/-- Point in polygon with holes. -/
def inRegionHolesI (P : IPolygonWithHoles) (p : IPoint) : Bool :=
  inRegionI P.outer p && P.holes.all fun h => !inOpenI h p

/-- **Point in polygon with holes**, exactly. -/
theorem mem_region_iff_inRegionHolesI (P : IPolygonWithHoles) (p : IPoint) :
    p.toPoint2D ∈ P.toPolygon.region ↔ inRegionHolesI P p = true := by
  simp only [PolygonWithHoles.region, toPolygon, mem_sdiff, mem_iUnion, List.mem_map,
    inRegionHolesI, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', region_toRawPolygon]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h hm => ?_⟩
    by_contra hc
    have hc : inOpenI h p = true := by simpa using hc
    exact h2 ⟨_, ⟨h, hm, rfl⟩, (mem_openRegion_iff h p).mpr hc⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨_, ⟨h, hm, rfl⟩, hp⟩
    have := h2 h hm
    rw [(mem_openRegion_iff h p).mp hp] at this
    exact Bool.noConfusion this

/-- RFC 7946 orientation: outer ring counterclockwise, holes clockwise. -/
def rfc7946Oriented (P : IPolygonWithHoles) : Bool :=
  decide (0 < signedArea2I P.outer) && P.holes.all fun h => decide (signedArea2I h < 0)

theorem rfc7946Oriented_spec {P : IPolygonWithHoles} (h : rfc7946Oriented P = true) :
    (toRawPolygon P.outer).IsCCW ∧ ∀ hole ∈ P.holes, (toRawPolygon hole).IsCW := by
  simp only [rfc7946Oriented, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨?_, fun hole hm => ?_⟩
  · show 0 < (toRawPolygon P.outer).signedArea2
    rw [signedArea2_toRawPolygon]; exact_mod_cast h.1
  · show (toRawPolygon hole).signedArea2 < 0
    rw [signedArea2_toRawPolygon]; exact_mod_cast h.2 hole hm

/-- A GeoJSON linear ring repeats its first point at the end; drop it. -/
def ofClosedRing (ring : List IPoint) : List IPoint := ring.dropLast

/-- A GeoJSON polygon (list of closed rings, the first one outer). -/
def ofGeoJSON : List (List IPoint) → Option IPolygonWithHoles
  | [] => none
  | o :: hs => some ⟨ofClosedRing o, hs.map ofClosedRing⟩

end IPolygonWithHoles

/-- A domain on integer rings. -/
abbrev IDomain := List IPolygonWithHoles

/-- Point in domain. -/
def inDomainI (D : IDomain) (p : IPoint) : Bool := D.any fun P => P.inRegionHolesI p

theorem mem_region_iff_inDomainI (D : IDomain) (p : IPoint) :
    p.toPoint2D ∈ PolygonalDomain.region (D.map IPolygonWithHoles.toPolygon) ↔
      inDomainI D p = true := by
  simp only [PolygonalDomain.region, mem_iUnion, List.mem_map, inDomainI, List.any_eq_true]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, hp⟩
    exact ⟨P, hP, (IPolygonWithHoles.mem_region_iff_inRegionHolesI P p).mp hp⟩
  · rintro ⟨P, hP, hp⟩
    exact ⟨_, ⟨P, hP, rfl⟩, (IPolygonWithHoles.mem_region_iff_inRegionHolesI P p).mpr hp⟩

/-! ## Boolean combinations -/

/-- A Boolean combination of domains. -/
inductive RegionExpr
  | domain (D : IDomain)
  | union (e f : RegionExpr)
  | inter (e f : RegionExpr)
  | diff (e f : RegionExpr)
  | compl (e : RegionExpr)

namespace RegionExpr

/-- The set a combination denotes. -/
noncomputable def toSet : RegionExpr → Set Point2D
  | domain D => PolygonalDomain.region (D.map IPolygonWithHoles.toPolygon)
  | union e f => e.toSet ∪ f.toSet
  | inter e f => e.toSet ∩ f.toSet
  | diff e f => e.toSet \ f.toSet
  | compl e => e.toSetᶜ

/-- Exact membership. -/
def memI : RegionExpr → IPoint → Bool
  | domain D, p => inDomainI D p
  | union e f, p => e.memI p || f.memI p
  | inter e f, p => e.memI p && f.memI p
  | diff e f, p => e.memI p && !f.memI p
  | compl e, p => !e.memI p

/-- **Point classification against a Boolean combination of domains.** -/
theorem memI_iff : ∀ (e : RegionExpr) (p : IPoint), e.memI p = true ↔ p.toPoint2D ∈ e.toSet
  | domain D, p => (mem_region_iff_inDomainI D p).symm
  | union e f, p => by simp [memI, toSet, memI_iff e p, memI_iff f p]
  | inter e f, p => by simp [memI, toSet, memI_iff e p, memI_iff f p]
  | diff e f, p => by simp [memI, toSet, ← memI_iff e p, ← memI_iff f p]
  | compl e, p => by simp [memI, toSet, ← memI_iff e p]

end RegionExpr

end ComputationalGeometry
