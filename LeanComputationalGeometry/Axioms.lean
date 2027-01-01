import LeanComputationalGeometry
import LeanComputationalGeometry.Examples.Basic
import LeanComputationalGeometry.Examples.Polygons
import LeanComputationalGeometry.Examples.Ears
import LeanComputationalGeometry.Examples.EarRegion
import LeanComputationalGeometry.Examples.TwoEars
import LeanComputationalGeometry.Examples.EarClip
import LeanComputationalGeometry.Examples.Certificate
import LeanComputationalGeometry.Examples.ExactComplete
import LeanComputationalGeometry.Examples.Circle
import LeanComputationalGeometry.Examples.Hull
import LeanComputationalGeometry.Examples.Voronoi
import LeanComputationalGeometry.Examples.Search
import LeanComputationalGeometry.Examples.Transform
import LeanComputationalGeometry.Examples.Line
import LeanComputationalGeometry.Examples.Rational
import LeanComputationalGeometry.Examples.Diameter
import LeanComputationalGeometry.Examples.Perturbation
import LeanComputationalGeometry.Examples.GreedyStab
import LeanComputationalGeometry.Examples.IntervalTree
import LeanComputationalGeometry.Examples.KdTree
import LeanComputationalGeometry.Examples.SegInter
import LeanComputationalGeometry.Examples.GIS
import LeanComputationalGeometry.Examples.Delaunay
import LeanComputationalGeometry.Examples.Space3D
import LeanComputationalGeometry.Examples.SpatialIndex
import LeanComputationalGeometry.Examples.Sphere
import LeanComputationalGeometry.Examples.Extremal
import LeanComputationalGeometry.Examples.Packing
import LeanComputationalGeometry.Examples.Intersection
import LeanComputationalGeometry.Examples.Interval
import LeanComputationalGeometry.Examples.VoronoiCover

/-!
# Axiom audit

Each theorem below may depend only on Lean's three standard axioms,
`propext`, `Classical.choice` and `Quot.sound`, which come in through
Mathlib's construction of the real numbers. If anything in this project adds
an `axiom` or leaves a proof unfinished (which shows up as `sorryAx`), the
expected messages stop matching and `lake build` fails.

This file is not imported by `LeanComputationalGeometry`; the library's glob
builds it.
-/

/-- info: 'ComputationalGeometry.orient_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_eq_det

/-- info: 'ComputationalGeometry.orient_eq_cross_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_eq_cross_sum

/-- info: 'ComputationalGeometry.orient_swap₁₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_swap₁₂

/-- info: 'ComputationalGeometry.orient_swap₂₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_swap₂₃

/-- info: 'ComputationalGeometry.orient_swap₁₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_swap₁₃

/-- info: 'ComputationalGeometry.orient_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_rotate

/-- info: 'ComputationalGeometry.orient_add_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_add_vec

/-- info: 'ComputationalGeometry.orient_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_lineMap

/-- info: 'ComputationalGeometry.orient_eq_zero_iff_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_eq_zero_iff_collinear

/-- info: 'ComputationalGeometry.orient_ne_zero_iff_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_ne_zero_iff_affineIndependent

/-- info: 'ComputationalGeometry.Segment.orient_eq_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Segment.orient_eq_zero_of_mem

/-- info: 'ComputationalGeometry.mem_toSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_toSet_iff

/-- info: 'ComputationalGeometry.properlyIntersect_iff_crossTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.properlyIntersect_iff_crossTest

/-- info: 'ComputationalGeometry.intersects_iff_crossTest_of_generalPosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersects_iff_crossTest_of_generalPosition

/-- info: 'ComputationalGeometry.intersects_iff_intersectTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersects_iff_intersectTest

/-- info: 'ComputationalGeometry.Triangle.signedArea2_eq_cross_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.signedArea2_eq_cross_sum

/-- info: 'ComputationalGeometry.Triangle.orient_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.orient_sum

/-- info: 'ComputationalGeometry.Triangle.orient_smul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.orient_smul_sum

/-- info: 'ComputationalGeometry.Triangle.mem_toSet_iff_containsTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_toSet_iff_containsTest

/-- info: 'ComputationalGeometry.Triangle.nondegenerate_iff_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.nondegenerate_iff_affineIndependent

/-- info: 'ComputationalGeometry.Triangle.segment_inter_segment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.segment_inter_segment_eq

/-- info: 'ComputationalGeometry.Triangle.isSimple_toPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.isSimple_toPolygon

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_translate

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_rotate

/-- info: 'ComputationalGeometry.Triangle.signedArea2_toPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.signedArea2_toPolygon

/-- info: 'ComputationalGeometry.Examples.diagonals_properlyIntersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.diagonals_properlyIntersect

/-- info: 'ComputationalGeometry.Examples.parallel_not_intersects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.parallel_not_intersects

/-- info: 'ComputationalGeometry.Examples.square_signedArea2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_signedArea2

/-- info: 'ComputationalGeometry.RawPolygon.reverse_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.reverse_edge

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_reverse

/-- info: 'ComputationalGeometry.RawPolygon.isCCW_reverse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isCCW_reverse_iff

/-- info: 'ComputationalGeometry.Triangle.mem_segment_iff_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_segment_iff_of_isCCW

/-- info: 'ComputationalGeometry.Triangle.mem_interior_toSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_interior_toSet_iff

/-- info: 'ComputationalGeometry.Triangle.mem_frontier_toSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_frontier_toSet_iff

/-- info: 'ComputationalGeometry.Triangle.mem_frontier_toSet_iff_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_frontier_toSet_iff_edges

/-- info: 'ComputationalGeometry.edgeContribution_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.edgeContribution_swap

/-- info: 'ComputationalGeometry.edgeContribution_of_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.edgeContribution_of_horizontal

/-- info: 'ComputationalGeometry.edgeContribution_of_orient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.edgeContribution_of_orient_eq_zero

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_rotate

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_reverse

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_translate

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_eq_zero_of_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_eq_zero_of_right

/-- info: 'ComputationalGeometry.RawPolygon.region_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.region_reverse

/-- info: 'ComputationalGeometry.RawPolygon.region_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.region_rotate

/-- info: 'ComputationalGeometry.RawPolygon.not_mem_region_of_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.not_mem_region_of_right

/-- info: 'ComputationalGeometry.Triangle.winding3_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.winding3_ne_zero_iff

/-- info: 'ComputationalGeometry.Triangle.mem_region_toPolygon_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_region_toPolygon_iff

/-- info: 'ComputationalGeometry.Triangle.mem_toRegion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_toRegion_iff

/-- info: 'ComputationalGeometry.Triangle.mem_toOpenRegion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.mem_toOpenRegion_iff

/-- info: 'ComputationalGeometry.Triangle.toRegion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.toRegion_eq

/-- info: 'ComputationalGeometry.Examples.ell_windingNumber_notch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ell_windingNumber_notch

/-- info: 'ComputationalGeometry.Examples.square_windingNumber_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_windingNumber_inside

/-- info: 'ComputationalGeometry.Triangle.exists_onEdge_mem_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.exists_onEdge_mem_segment

/-- info: 'ComputationalGeometry.Triangle.disjoint_toSet_of_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.disjoint_toSet_of_avoid

/-- info: 'ComputationalGeometry.Triangle.segment_inter_segment_eq_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.segment_inter_segment_eq_of_not_mem

/-- info: 'ComputationalGeometry.RawPolygon.distinct5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.distinct5

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.vertex_mem_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.vertex_mem_edge

/-- info: 'ComputationalGeometry.RawPolygon.not_isEar_of_reflexVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.not_isEar_of_reflexVertex

/-- info: 'ComputationalGeometry.RawPolygon.not_isEar_of_locallyDegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.not_isEar_of_locallyDegenerate

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.disjoint_edge_earDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.disjoint_edge_earDiagonal

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.edge_prev_prev_inter_earDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.edge_prev_prev_inter_earDiagonal

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.earDiagonal_inter_edge_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.earDiagonal_inter_edge_next

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.earDiagonal_relInterior_inter_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.earDiagonal_relInterior_inter_boundary

/-- info: 'ComputationalGeometry.RawPolygon.Relabel.isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.Relabel.isSimple

/-- info: 'ComputationalGeometry.RawPolygon.Relabel.region_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.Relabel.region_eq

/-- info: 'ComputationalGeometry.RawPolygon.removeEar_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.removeEar_n

/-- info: 'ComputationalGeometry.RawPolygon.sum_edges_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sum_edges_removeEar

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_removeEar

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_removeEar

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.isSimple_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.isSimple_removeEar

/-- info: 'ComputationalGeometry.RawPolygon.region_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.region_removeEar

/-- info: 'ComputationalGeometry.SimplePolygon.toRegion_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.toRegion_removeEar

/-- info: 'ComputationalGeometry.Examples.square_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_isSimple

/-- info: 'ComputationalGeometry.Examples.square_isEar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_isEar_zero

/-- info: 'ComputationalGeometry.Examples.square_removeEar_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_removeEar_isSimple

/-- info: 'ComputationalGeometry.Examples.ell_not_isEar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ell_not_isEar_zero

/-- info: 'ComputationalGeometry.Examples.ell_isEar_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ell_isEar_one

/-- info: 'ComputationalGeometry.Examples.square_isEar_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_isEar_two

/-- info: 'ComputationalGeometry.Examples.ell_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ell_isSimple

/-- info: 'ComputationalGeometry.Examples.ell_removeEar_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ell_removeEar_isSimple

/-- info: 'ComputationalGeometry.mem_segment_of_orient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_segment_of_orient_eq_zero

/-- info: 'ComputationalGeometry.edgeContribution_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.edgeContribution_eventually_eq

/-- info: 'ComputationalGeometry.RawPolygon.sum_sub_next_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sum_sub_next_mul

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_eventually_eq

/-- info: 'ComputationalGeometry.RawPolygon.continuousAt_windingNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.continuousAt_windingNumber

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_eq_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_eq_of_isPreconnected

/-- info: 'ComputationalGeometry.RawPolygon.isClosed_onBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isClosed_onBoundary

/-- info: 'ComputationalGeometry.RawPolygon.isOpen_openRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isOpen_openRegion

/-- info: 'ComputationalGeometry.RawPolygon.isClosed_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isClosed_region

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_eventually_eq_add_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_eventually_eq_add_edge

/-- info: 'ComputationalGeometry.SimplePolygon.isOpen_toOpenRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.isOpen_toOpenRegion

/-- info: 'ComputationalGeometry.Triangle.winding3_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.winding3_eq_one

/-- info: 'ComputationalGeometry.Triangle.isPreconnected_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.isPreconnected_interior

/-- info: 'ComputationalGeometry.Triangle.closure_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.closure_interior

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.disjoint_edge_earTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.disjoint_edge_earTriangle

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.not_onBoundary_of_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.not_onBoundary_of_mem_interior

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.not_mem_edge_of_mem_openSegment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.not_mem_edge_of_mem_openSegment

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_sides

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.exists_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.exists_sides

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.windingNumber_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.windingNumber_eq_one

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.interior_earTriangle_subset_openRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.interior_earTriangle_subset_openRegion

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.earTriangle_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.earTriangle_subset_region

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.earDiagonal_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.earDiagonal_subset_region

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.region_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.region_removeEar

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.disjoint_openRegion_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.disjoint_openRegion_removeEar

/-- info: 'ComputationalGeometry.SimplePolygon.toRegion_eq_removeEar_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.toRegion_eq_removeEar_union

/-- info: 'ComputationalGeometry.SimplePolygon.disjoint_toOpenRegion_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.disjoint_toOpenRegion_removeEar

/-- info: 'ComputationalGeometry.Examples.square_windsZeroOrOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_windsZeroOrOne

/-- info: 'ComputationalGeometry.Examples.ell_windsZeroOrOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ell_windsZeroOrOne

/-- info: 'ComputationalGeometry.Examples.ellCW_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ellCW_isSimple

/-- info: 'ComputationalGeometry.Examples.ellCW_isEar_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ellCW_isEar_two

/-- info: 'ComputationalGeometry.Examples.ellCW_earTriangle_not_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ellCW_earTriangle_not_subset_region

/-- info: 'ComputationalGeometry.Examples.ellCW_not_windsZeroOrOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ellCW_not_windsZeroOrOne

/-- info: 'ComputationalGeometry.RawPolygon.onBoundary_removeEar_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.onBoundary_removeEar_or

/-- info: 'ComputationalGeometry.Triangle.winding3_eq_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Triangle.winding3_eq_zero_of_not_mem

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.windsZeroOrOne_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.windsZeroOrOne_removeEar

/-- info: 'ComputationalGeometry.SimplePolygon.windsZeroOrOne_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.windsZeroOrOne_removeEar

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.reverse

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.not_forall_orient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.not_forall_orient_eq_zero

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_edge_y_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_edge_y_ne

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_orient_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_orient_ne_zero

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.dot_pos_of_locallyDegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.dot_pos_of_locallyDegenerate

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.eventually_leftSector_not_onBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.eventually_leftSector_not_onBoundary

/-- info: 'ComputationalGeometry.RawPolygon.isPreconnected_leftSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isPreconnected_leftSector

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.eventually_thinLeft_not_onBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.eventually_thinLeft_not_onBoundary

/-- info: 'ComputationalGeometry.RawPolygon.eventually_mem_thinLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.eventually_mem_thinLeft

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.eventually_thinLeft_meets_leftSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.eventually_thinLeft_meets_leftSector

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.eventually_thinLeft_meets_leftSector_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.eventually_thinLeft_meets_leftSector_next

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_left_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_left_value

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_approach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_approach

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_sides₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_sides₂

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.windingNumber_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.windingNumber_cases

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.abs_windingNumber_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.abs_windingNumber_le_one

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.windsZeroOrOne_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.windsZeroOrOne_of_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.windingNumber_eq_zero_or_neg_one_of_isCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.windingNumber_eq_zero_or_neg_one_of_isCW

/-- info: 'ComputationalGeometry.RawPolygon.WindsZeroOrOne.signedArea2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.WindsZeroOrOne.signedArea2_nonneg

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.earTriangle_subset_region_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.earTriangle_subset_region_of_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.interior_earTriangle_subset_openRegion_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.interior_earTriangle_subset_openRegion_of_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.region_removeEar_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.region_removeEar_of_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.disjoint_openRegion_removeEar_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.disjoint_openRegion_removeEar_of_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.windsZeroOrOne_removeEar_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.windsZeroOrOne_removeEar_of_isCCW

/-- info: 'ComputationalGeometry.SimplePolygon.windsZeroOrOne_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.windsZeroOrOne_of_isCCW

/-- info: 'ComputationalGeometry.SimplePolygon.toRegion_eq_removeEar_union_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.toRegion_eq_removeEar_union_of_isCCW

/-- info: 'ComputationalGeometry.SimplePolygon.disjoint_toOpenRegion_removeEar_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.disjoint_toOpenRegion_removeEar_of_isCCW

/-- info: 'ComputationalGeometry.edgeContribution_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.edgeContribution_mk

/-- info: 'ComputationalGeometry.integral_edgeContribution_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.integral_edgeContribution_mk

/-- info: 'ComputationalGeometry.integral_crossSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.integral_crossSign

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_eq_integral

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_nonneg_of_windingNumber_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_nonneg_of_windingNumber_nonneg

/-- info: 'ComputationalGeometry.Examples.square_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_isCCW

/-- info: 'ComputationalGeometry.Examples.ell_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ell_isCCW

/-- info: 'ComputationalGeometry.Examples.ellCW_isCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ellCW_isCW

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_side_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_side_values

/-- info: 'ComputationalGeometry.RawPolygon.iterate_next_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.iterate_next_inj

/-- info: 'ComputationalGeometry.RawPolygon.exists_iterate_next_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.exists_iterate_next_eq

/-- info: 'ComputationalGeometry.RawPolygon.sum_range_iterate_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sum_range_iterate_next

/-- info: 'ComputationalGeometry.RawPolygon.windingNumber_chain_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.windingNumber_chain_add

/-- info: 'ComputationalGeometry.RawPolygon.onBoundary_chain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.onBoundary_chain_iff

/-- info: 'ComputationalGeometry.RawPolygon.onBoundary_chain_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.onBoundary_chain_or

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.vertex_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.vertex_injective

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.symm

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.eq_or_eq_of_onBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.eq_or_eq_of_onBoundary

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.mem_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.mem_edge

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.isSimple_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.isSimple_chain

/-- info: 'ComputationalGeometry.RawPolygon.exists_left_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.exists_left_near

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.windsZeroOrOne_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.windsZeroOrOne_chain

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.openRegion_chain_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.openRegion_chain_subset

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.disjoint_openRegion_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.disjoint_openRegion_chain

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_convexVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_convexVertex

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.eq_of_mem_edge_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.eq_of_mem_edge_inter

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.openSegment_subset_openRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.openSegment_subset_openRegion

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.isDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.isDiagonal

/-- info: 'ComputationalGeometry.RawPolygon.ConvexVertex.exists_isDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.ConvexVertex.exists_isDiagonal

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_diagonal

/-- info: 'ComputationalGeometry.RawPolygon.chain_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.chain_two_eq

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.isEar_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.isEar_two

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.exists_ear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.exists_ear

/-- info: 'ComputationalGeometry.RawPolygon.isEar_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isEar_chain

/-- info: 'ComputationalGeometry.RawPolygon.IsDiagonal.interior_earTriangle_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsDiagonal.interior_earTriangle_subset

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_ear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_ear

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_two_nonoverlapping_ears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_two_nonoverlapping_ears

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_two_ears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_two_ears

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_ear_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_ear_of_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_two_nonoverlapping_ears_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_two_nonoverlapping_ears_of_isCCW

/-- info: 'ComputationalGeometry.SimplePolygon.exists_ear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.exists_ear

/-- info: 'ComputationalGeometry.SimplePolygon.isEar_someEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.isEar_someEar

/-- info: 'ComputationalGeometry.SimplePolygon.exists_ear_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.exists_ear_of_isCCW

/-- info: 'ComputationalGeometry.SimplePolygon.exists_two_nonoverlapping_ears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.exists_two_nonoverlapping_ears

/-- info: 'ComputationalGeometry.SimplePolygon.exists_two_nonoverlapping_ears_of_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.exists_two_nonoverlapping_ears_of_isCCW

/-- info: 'ComputationalGeometry.Examples.pentagon_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.pentagon_isSimple

/-- info: 'ComputationalGeometry.Examples.squareMid_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.squareMid_isSimple

/-- info: 'ComputationalGeometry.Examples.comb_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.comb_isSimple

/-- info: 'ComputationalGeometry.Examples.comb_isEar_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.comb_isEar_two

/-- info: 'ComputationalGeometry.Examples.comb_isEar_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.comb_isEar_six

/-! ## Ear clipping -/

/-- info: 'ComputationalGeometry.RawPolygon.earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.earClip

/-- info: 'ComputationalGeometry.RawPolygon.exists_earClip_eq_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.exists_earClip_eq_cons

/-- info: 'ComputationalGeometry.RawPolygon.earClip_of_n_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.earClip_of_n_eq_three

/-- info: 'ComputationalGeometry.RawPolygon.eq_earTriangle_toPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.eq_earTriangle_toPolygon

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.isCCW_earTriangle_of_n_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.isCCW_earTriangle_of_n_eq_three

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.windingNumber_removeEar_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.windingNumber_removeEar_eq_zero

/-- info: 'ComputationalGeometry.RawPolygon.IsEar.openRegion_removeEar_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsEar.openRegion_removeEar_subset

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.earClip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.earClip_spec

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.length_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.length_earClip

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.isCCW_of_mem_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.isCCW_of_mem_earClip

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.sum_signedArea2_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.sum_signedArea2_earClip

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.mem_region_iff_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.mem_region_iff_earClip

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.interior_subset_openRegion_of_mem_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.interior_subset_openRegion_of_mem_earClip

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.pairwise_disjoint_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.pairwise_disjoint_earClip

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.isCCW_of_windsZeroOrOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.isCCW_of_windsZeroOrOne

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.isCCW_iff_windsZeroOrOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.isCCW_iff_windsZeroOrOne

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.isCCW_or_isCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.isCCW_or_isCW

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.signedArea2_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.signedArea2_ne_zero

/-- info: 'ComputationalGeometry.SimplePolygon.earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.earClip

/-- info: 'ComputationalGeometry.SimplePolygon.length_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.length_earClip

/-- info: 'ComputationalGeometry.SimplePolygon.isCCW_of_mem_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.isCCW_of_mem_earClip

/-- info: 'ComputationalGeometry.SimplePolygon.sum_signedArea2_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.sum_signedArea2_earClip

/-- info: 'ComputationalGeometry.SimplePolygon.mem_toRegion_iff_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.mem_toRegion_iff_earClip

/-- info: 'ComputationalGeometry.SimplePolygon.interior_subset_toOpenRegion_of_mem_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.interior_subset_toOpenRegion_of_mem_earClip

/-- info: 'ComputationalGeometry.SimplePolygon.pairwise_disjoint_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.pairwise_disjoint_earClip

/-- info: 'ComputationalGeometry.SimplePolygon.isCCW_or_isCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.isCCW_or_isCW

/-- info: 'ComputationalGeometry.SimplePolygon.signedArea2_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.signedArea2_ne_zero

/-- info: 'ComputationalGeometry.SimplePolygon.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.reverse

/-- info: 'ComputationalGeometry.SimplePolygon.toRegion_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.toRegion_reverse

/-- info: 'ComputationalGeometry.SimplePolygon.toOpenRegion_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.toOpenRegion_reverse

/-- info: 'ComputationalGeometry.SimplePolygon.orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.orientCCW

/-- info: 'ComputationalGeometry.SimplePolygon.isCCW_orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.isCCW_orientCCW

/-- info: 'ComputationalGeometry.SimplePolygon.windsZeroOrOne_orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.windsZeroOrOne_orientCCW

/-- info: 'ComputationalGeometry.SimplePolygon.toRegion_orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.toRegion_orientCCW

/-- info: 'ComputationalGeometry.SimplePolygon.toOpenRegion_orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.toOpenRegion_orientCCW

/-- info: 'ComputationalGeometry.SimplePolygon.mem_toRegion_iff_earClip_orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.mem_toRegion_iff_earClip_orientCCW

/-- info: 'ComputationalGeometry.Examples.square_length_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_length_earClip

/-- info: 'ComputationalGeometry.Examples.comb_windsZeroOrOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.comb_windsZeroOrOne

/-- info: 'ComputationalGeometry.Examples.comb_length_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.comb_length_earClip

/-- info: 'ComputationalGeometry.Examples.ellCW_orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.ellCW_orientCCW

/-- info: 'ComputationalGeometry.Examples.flat_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.flat_earClip

/-! ## Checking triangulations -/

/-- info: 'ComputationalGeometry.dense_orient_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dense_orient_ne_zero

/-- info: 'ComputationalGeometry.RawPolygon.offLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.offLines

/-- info: 'ComputationalGeometry.RawPolygon.offLines_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.offLines_eq

/-- info: 'ComputationalGeometry.RawPolygon.isOpen_offLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isOpen_offLines

/-- info: 'ComputationalGeometry.RawPolygon.dense_offLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.dense_offLines

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.not_onBoundary_of_mem_offLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.not_onBoundary_of_mem_offLines

/-- info: 'ComputationalGeometry.RawPolygon.idxTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.idxTriangle

/-- info: 'ComputationalGeometry.RawPolygon.winding3_idxTriangle_of_mem_offLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.winding3_idxTriangle_of_mem_offLines

/-- info: 'ComputationalGeometry.RawPolygon.sideCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sideCount

/-- info: 'ComputationalGeometry.RawPolygon.edgeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.edgeCount

/-- info: 'ComputationalGeometry.RawPolygon.sum_map_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sum_map_sides

/-- info: 'ComputationalGeometry.RawPolygon.sum_edges_eq_sum_edgeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sum_edges_eq_sum_edgeCount

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.sum_sides_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.sum_sides_eq

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.windingNumber_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.windingNumber_eq_sum

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.signedArea2_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.signedArea2_eq_sum

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_eq_of_no_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_eq_of_no_edge

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_eq_reverse_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_eq_reverse_add_one

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.exists_triangle_side_of_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.exists_triangle_side_of_edge

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.idxTriangle_vertices_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.idxTriangle_vertices_ne

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.nonempty

/-- info: 'ComputationalGeometry.RawPolygon.sideCount_sum_eq_three_mul_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sideCount_sum_eq_three_mul_length

/-- info: 'ComputationalGeometry.RawPolygon.edgeCount_sum_eq_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.edgeCount_sum_eq_n

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.exists_triangle_at_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.exists_triangle_at_vertex

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.signedArea2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.signedArea2_pos

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.sum_signedArea2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.sum_signedArea2_pos

/-- info: 'ComputationalGeometry.RawPolygon.edgeCount_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.edgeCount_pos_iff

/-- info: 'ComputationalGeometry.RawPolygon.sideCount_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sideCount_pos_iff

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_pos_iff_reverse_pos_of_no_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_pos_iff_reverse_pos_of_no_edge

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_difference_eq_edgeCount_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.sideCount_difference_eq_edgeCount_difference

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.exists_opposite_triangle_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.exists_opposite_triangle_side

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.region_eq_setOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.region_eq_setOf

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.triangle_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.triangle_subset_region

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.vertex_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.vertex_mem_region

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.range_vertex_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.range_vertex_subset_region

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.signedArea_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.signedArea_eq_sum

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.windingNumber_eq_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.windingNumber_eq_count

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.polygon_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.polygon_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.pairwise_disjoint_of_sum_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.pairwise_disjoint_of_sum_le_one

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.pairwise_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.pairwise_disjoint

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.mem_region_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.mem_region_iff

/-- info: 'ComputationalGeometry.RawPolygon.exists_vertex_removeEar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.exists_vertex_removeEar

/-- info: 'ComputationalGeometry.RawPolygon.corners_mem_range_of_mem_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.corners_mem_range_of_mem_earClip

/-- info: 'ComputationalGeometry.RawPolygon.mem_range_of_mem_earClip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.mem_range_of_mem_earClip

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.region_subset_closure_openRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.region_subset_closure_openRegion

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.closure_openRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.closure_openRegion

/-- info: 'ComputationalGeometry.Examples.square_isTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_isTriangulation

/-- info: 'ComputationalGeometry.Examples.square_isTriangulation'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.square_isTriangulation'

/-- info: 'ComputationalGeometry.Examples.comb_isTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.comb_isTriangulation

/-! ## Completeness of the triangulation check -/

/-- info: 'ComputationalGeometry.RawPolygon.mapTri' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.mapTri

/-- info: 'ComputationalGeometry.RawPolygon.sideCount_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sideCount_cons

/-- info: 'ComputationalGeometry.RawPolygon.sideCount_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sideCount_map

/-- info: 'ComputationalGeometry.RawPolygon.sideCount_map_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sideCount_map_eq_zero

/-- info: 'ComputationalGeometry.RawPolygon.IsTriangulation.relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsTriangulation.relabel

/-- info: 'ComputationalGeometry.RawPolygon.isTriangulation_cons_dropLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isTriangulation_cons_dropLast

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_isTriangulation_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_isTriangulation_aux

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_isTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_isTriangulation

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_isTriangulation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_isTriangulation_iff

/-- info: 'ComputationalGeometry.SimplePolygon.exists_isTriangulation_orientCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.SimplePolygon.exists_isTriangulation_orientCCW

/-- info: 'ComputationalGeometry.orient_toPoint2D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_toPoint2D

/-- info: 'ComputationalGeometry.intersects_iff_intersectTestI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersects_iff_intersectTestI

/-- info: 'ComputationalGeometry.properlyIntersect_iff_crossTestI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.properlyIntersect_iff_crossTestI

/-- info: 'ComputationalGeometry.onSegI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.onSegI_iff

/-- info: 'ComputationalGeometry.ITriangle.mem_toSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ITriangle.mem_toSet_iff

/-- info: 'ComputationalGeometry.ITriangle.mem_interior_toSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ITriangle.mem_interior_toSet_iff

/-- info: 'ComputationalGeometry.signedArea2_toRawPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.signedArea2_toRawPolygon

/-- info: 'ComputationalGeometry.windingNumber_toRawPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.windingNumber_toRawPolygon

/-- info: 'ComputationalGeometry.region_toRawPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.region_toRawPolygon

/-- info: 'ComputationalGeometry.checkTriangulationI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkTriangulationI_sound

/-- info: 'ComputationalGeometry.earClipI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.earClipI_sound

/-- info: 'ComputationalGeometry.isSimpleI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isSimpleI_iff

/-- info: 'ComputationalGeometry.earClipI_region_and_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.earClipI_region_and_disjoint

/-- info: 'ComputationalGeometry.RawPolygon.relabelEraseIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.relabelEraseIdx

/-- info: 'ComputationalGeometry.isEarAtI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isEarAtI_iff

/-- info: 'ComputationalGeometry.findEarI_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.findEarI_isSome

/-- info: 'ComputationalGeometry.earClipI_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.earClipI_complete

/-- info: 'ComputationalGeometry.earClipI_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.earClipI_isSome_iff

/-- info: 'ComputationalGeometry.dist_sq_eq_sqDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dist_sq_eq_sqDist

/-- info: 'ComputationalGeometry.two_mul_dot_sub_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.two_mul_dot_sub_sub

/-- info: 'ComputationalGeometry.orient_mul_sqDist_eq_projected_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_mul_sqDist_eq_projected_det

/-- info: 'ComputationalGeometry.dot_sub_endpoint_strict_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dot_sub_endpoint_strict_between

/-- info: 'ComputationalGeometry.dist_lt_dist_iff_sqDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dist_lt_dist_iff_sqDist

/-- info: 'ComputationalGeometry.dist_projLine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dist_projLine_le

/-- info: 'ComputationalGeometry.dot_sub_projLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dot_sub_projLine

/-- info: 'ComputationalGeometry.inCircle_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_eq_mul

/-- info: 'ComputationalGeometry.eq_circumcenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.eq_circumcenter

/-- info: 'ComputationalGeometry.existsUnique_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.existsUnique_sphere

/-- info: 'ComputationalGeometry.inCircle_pos_iff_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_pos_iff_sphere

/-- info: 'ComputationalGeometry.inCircle_eq_zero_iff_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_eq_zero_iff_sphere

/-- info: 'ComputationalGeometry.inCircle_neg_iff_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_neg_iff_sphere

/-- info: 'ComputationalGeometry.inCircle_pos_iff_of_cw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_pos_iff_of_cw

/-- info: 'ComputationalGeometry.not_exists_equidistant_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_exists_equidistant_of_collinear

/-- info: 'ComputationalGeometry.inCircle_toPoint2D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_toPoint2D

/-- info: 'ComputationalGeometry.inCircleI_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircleI_pos_iff

/-- info: 'ComputationalGeometry.dist_lt_dist_iff_sqDistI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dist_lt_dist_iff_sqDistI

/-- info: 'ComputationalGeometry.cone_of_orient_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cone_of_orient_nonneg

/-- info: 'ComputationalGeometry.RawPolygon.mem_convexHull_of_mem_halfPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.mem_convexHull_of_mem_halfPlanes

/-- info: 'ComputationalGeometry.RawPolygon.halfPlanes_eq_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.halfPlanes_eq_convexHull

/-- info: 'ComputationalGeometry.RawPolygon.convexHull_eq_of_subset_halfPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.convexHull_eq_of_subset_halfPlanes

/-- info: 'ComputationalGeometry.checkHullI_sound_polygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkHullI_sound_polygon

/-- info: 'ComputationalGeometry.checkHullI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkHullI_sound

/-- info: 'ComputationalGeometry.convexHullI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHullI_sound

/-- info: 'ComputationalGeometry.mem_voronoiCell_iff_halfPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_voronoiCell_iff_halfPlanes

/-- info: 'ComputationalGeometry.convex_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convex_voronoiCell

/-- info: 'ComputationalGeometry.isClosed_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isClosed_voronoiCell

/-- info: 'ComputationalGeometry.emptyCircle_iff_inCircle_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.emptyCircle_iff_inCircle_nonpos

/-- info: 'ComputationalGeometry.circumcenter_mem_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circumcenter_mem_voronoiCell

/-- info: 'ComputationalGeometry.argminI_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.argminI_spec

/-- info: 'ComputationalGeometry.nearestI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.nearestI_sound

/-- info: 'ComputationalGeometry.mem_allPairs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_allPairs_iff

/-- info: 'ComputationalGeometry.closestPairI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.closestPairI_sound

/-- info: 'ComputationalGeometry.emptyCircleI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.emptyCircleI_iff

/-- info: 'ComputationalGeometry.checkDelaunayI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkDelaunayI_sound

/-- info: 'ComputationalGeometry.checkDelaunayI_voronoi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkDelaunayI_voronoi

/-- info: 'ComputationalGeometry.lowerBound_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lowerBound_spec

/-- info: 'ComputationalGeometry.lowerBoundCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lowerBoundCost_le

/-- info: 'ComputationalGeometry.rangeCount_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rangeCount_eq_card

/-- info: 'ComputationalGeometry.rangeCountCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rangeCountCost_le

/-! The worked examples evaluated with `decide +kernel` use no axiom beyond the standard ones. -/
/-- info: 'ComputationalGeometry.Examples.Search.rangeCount_3_13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.Search.rangeCount_3_13

/-- info: 'ComputationalGeometry.orient_linMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_linMap

/-- info: 'ComputationalGeometry.orient_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_rotation

/-- info: 'ComputationalGeometry.sqDist_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sqDist_rotation

/-- info: 'ComputationalGeometry.inCircle_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_rotation

/-- info: 'ComputationalGeometry.inCircle_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_scale

/-- info: 'ComputationalGeometry.inCircle_eq_sqDist_orient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_eq_sqDist_orient

/-- info: 'ComputationalGeometry.dual_aboveBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dual_aboveBy

/-- info: 'ComputationalGeometry.dualPoint_dualLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dualPoint_dualLine

/-- info: 'ComputationalGeometry.orient_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_lift

/-- info: 'ComputationalGeometry.liftRing_locallyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.liftRing_locallyConvex

/-- info: 'ComputationalGeometry.liftRing_verticesLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.liftRing_verticesLeft

/-- info: 'ComputationalGeometry.liftRing_halfPlanes_eq_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.liftRing_halfPlanes_eq_convexHull

/-- info: 'ComputationalGeometry.mem_line_iff_orient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_line_iff_orient

/-- info: 'ComputationalGeometry.lineInter_mem_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineInter_mem_left

/-- info: 'ComputationalGeometry.lineInter_mem_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineInter_mem_right

/-- info: 'ComputationalGeometry.eq_lineInter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.eq_lineInter

/-- info: 'ComputationalGeometry.mem_line_inter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_line_inter_iff

/-- info: 'ComputationalGeometry.leftOfAllI_iff_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftOfAllI_iff_mem_convexHull

/-- info: 'ComputationalGeometry.cross_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cross_trans

/-- info: 'ComputationalGeometry.cross_trans_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cross_trans_strict

/-- info: 'ComputationalGeometry.orient_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_pop

/-- info: 'ComputationalGeometry.orient_push_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_push_before

/-- info: 'ComputationalGeometry.orient_propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_propagate

/-- info: 'ComputationalGeometry.stackEdges_propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.stackEdges_propagate

/-- info: 'ComputationalGeometry.popPush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.popPush_spec

/-- info: 'ComputationalGeometry.ChainInv.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ChainInv.push

/-- info: 'ComputationalGeometry.ChainInv.foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ChainInv.foldl

/-- info: 'ComputationalGeometry.chainInv_halfChainI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.chainInv_halfChainI

/-- info: 'ComputationalGeometry.msortI_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.msortI_perm

/-- info: 'ComputationalGeometry.pairwise_msortI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.pairwise_msortI

/-- info: 'ComputationalGeometry.mem_dedupAdj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_dedupAdj

/-- info: 'ComputationalGeometry.pairwise_ne_dedupAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.pairwise_ne_dedupAdj

/-- info: 'ComputationalGeometry.mem_sortedPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_sortedPts

/-- info: 'ComputationalGeometry.pairwise_sortedPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.pairwise_sortedPts

/-- info: 'ComputationalGeometry.allEdges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.allEdges_iff

/-- info: 'ComputationalGeometry.allTriples_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.allTriples_iff

/-- info: 'ComputationalGeometry.AllEdges.glue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.AllEdges.glue

/-- info: 'ComputationalGeometry.AllTriples.glue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.AllTriples.glue

/-- info: 'ComputationalGeometry.allEdges_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.allEdges_reverse

/-- info: 'ComputationalGeometry.allTriples_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.allTriples_reverse

/-- info: 'ComputationalGeometry.leftOfAllI_of_allEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftOfAllI_of_allEdges

/-- info: 'ComputationalGeometry.turnsLeftI_of_allTriples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.turnsLeftI_of_allTriples

/-- info: 'ComputationalGeometry.halfChainI_map_negP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.halfChainI_map_negP

/-- info: 'ComputationalGeometry.orientI_eq_zero_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientI_eq_zero_of_collinear

/-- info: 'ComputationalGeometry.junction_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.junction_pos

/-- info: 'ComputationalGeometry.onSegI_of_collinear_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.onSegI_of_collinear_between

/-- info: 'ComputationalGeometry.checkHullI_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkHullI_chains

/-- info: 'ComputationalGeometry.monotoneChainI_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.monotoneChainI_valid

/-- info: 'ComputationalGeometry.convexHullI_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHullI_eq

/-- info: 'ComputationalGeometry.convexHullI_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHullI_complete

/-- info: 'ComputationalGeometry.monotoneChainI_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.monotoneChainI_correct

/-- info: 'ComputationalGeometry.mergeCostF_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mergeCostF_le

/-- info: 'ComputationalGeometry.msortCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.msortCost_le

/-- info: 'ComputationalGeometry.dedupCost_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dedupCost_le

/-- info: 'ComputationalGeometry.popPushCost_add_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.popPushCost_add_length

/-- info: 'ComputationalGeometry.chainCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.chainCost_le

/-- info: 'ComputationalGeometry.monotoneChainCost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.monotoneChainCost_le

/-- info: 'ComputationalGeometry.sqDist_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sqDist_lineMap

/-- info: 'ComputationalGeometry.dist_closestOnSeg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dist_closestOnSeg_le

/-- info: 'ComputationalGeometry.isLeast_segSqDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isLeast_segSqDist

/-- info: 'ComputationalGeometry.QPoint.toPoint2D_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.QPoint.toPoint2D_injective

/-- info: 'ComputationalGeometry.toPoint2D_toQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.toPoint2D_toQ

/-- info: 'ComputationalGeometry.orient_toPoint2D_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_toPoint2D_Q

/-- info: 'ComputationalGeometry.inCircle_toPoint2D_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inCircle_toPoint2D_Q

/-- info: 'ComputationalGeometry.lineMap_toPoint2D_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineMap_toPoint2D_Q

/-- info: 'ComputationalGeometry.lineInterQ_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineInterQ_eq_none_iff

/-- info: 'ComputationalGeometry.lineInterQ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineInterQ_spec

/-- info: 'ComputationalGeometry.lineClassQ_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineClassQ_unique

/-- info: 'ComputationalGeometry.lineClassQ_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineClassQ_parallel

/-- info: 'ComputationalGeometry.lineClassQ_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineClassQ_same

/-- info: 'ComputationalGeometry.projLineQ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.projLineQ_spec

/-- info: 'ComputationalGeometry.closestOnSegQ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.closestOnSegQ_spec

/-- info: 'ComputationalGeometry.segSqDistQ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.segSqDistQ_spec

/-- info: 'ComputationalGeometry.segSqDistQ_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.segSqDistQ_isLeast

/-- info: 'ComputationalGeometry.circumcenterQ_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circumcenterQ_eq_none_iff

/-- info: 'ComputationalGeometry.circumcenterQ_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circumcenterQ_spec

/-- info: 'ComputationalGeometry.affineQ_toPoint2D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.affineQ_toPoint2D

/-- info: 'ComputationalGeometry.orientQ_affineQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientQ_affineQ

/-- info: 'ComputationalGeometry.farthestPairI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.farthestPairI_sound

/-- info: 'ComputationalGeometry.sublist_pair_of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sublist_pair_of_mem

/-- info: 'ComputationalGeometry.diam_ptSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.diam_ptSet_eq

/-- info: 'ComputationalGeometry.diam_ptSet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.diam_ptSet_eq_zero

/-- info: 'ComputationalGeometry.diam_ptSet_monotoneChainI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.diam_ptSet_monotoneChainI

/-- info: 'ComputationalGeometry.diameterViaHullI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.diameterViaHullI_sound

/-- info: 'ComputationalGeometry.checkDelaunayI_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkDelaunayI_nil

/-- info: 'ComputationalGeometry.checkDelaunayI_sublist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkDelaunayI_sublist

/-- info: 'ComputationalGeometry.mem_farCell_iff_halfPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_farCell_iff_halfPlanes

/-- info: 'ComputationalGeometry.convex_farCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convex_farCell

/-- info: 'ComputationalGeometry.isClosed_farCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isClosed_farCell

/-- info: 'ComputationalGeometry.farCell_tie_of_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.farCell_tie_of_mem_convexHull

/-- info: 'ComputationalGeometry.farthestI_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.farthestI_sound

/-- info: 'ComputationalGeometry.sosCoeff₂_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sosCoeff₂_ne_zero

/-- info: 'ComputationalGeometry.orient_pert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_pert

/-- info: 'ComputationalGeometry.orientSoS_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientSoS_ne_zero

/-- info: 'ComputationalGeometry.orientSoS_of_ne_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientSoS_of_ne_zero

/-- info: 'ComputationalGeometry.quad_sign_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.quad_sign_eventually

/-- info: 'ComputationalGeometry.orientSoS_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientSoS_spec

/-- info: 'ComputationalGeometry.orientSoS_swap₁₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientSoS_swap₁₂

/-- info: 'ComputationalGeometry.sortedR_sortByRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sortedR_sortByRight

/-- info: 'ComputationalGeometry.stabPass_stabs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.stabPass_stabs

/-- info: 'ComputationalGeometry.stabPass_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.stabPass_disjoint

/-- info: 'ComputationalGeometry.greedyStab_stabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.greedyStab_stabs

/-- info: 'ComputationalGeometry.greedyStab_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.greedyStab_optimal

/-- info: 'ComputationalGeometry.IvTree.mem_query_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IvTree.mem_query_iff

/-- info: 'ComputationalGeometry.IvTree.elems_buildF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IvTree.elems_buildF

/-- info: 'ComputationalGeometry.IvTree.inv_buildF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IvTree.inv_buildF

/-- info: 'ComputationalGeometry.IvTree.mem_query_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IvTree.mem_query_build

/-- info: 'ComputationalGeometry.KdTree.mem_rangeQuery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTree.mem_rangeQuery_iff

/-- info: 'ComputationalGeometry.KdTree.elems_buildF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTree.elems_buildF

/-- info: 'ComputationalGeometry.KdTree.inv_buildF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTree.inv_buildF

/-- info: 'ComputationalGeometry.KdTree.mem_rangeQuery_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTree.mem_rangeQuery_build

/-- info: 'ComputationalGeometry.Examples.Hull.squareTwice_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.Hull.squareTwice_accepted

/-- info: 'ComputationalGeometry.Examples.Hull.squareTwice_locallyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.Hull.squareTwice_locallyConvex

/-- info: 'ComputationalGeometry.Examples.Hull.squareTwice_not_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.Hull.squareTwice_not_simple

/-- info: 'ComputationalGeometry.cone_no_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cone_no_opposite

/-- info: 'ComputationalGeometry.RawPolygon.openSegment_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.openSegment_of_collinear

/-- info: 'ComputationalGeometry.RawPolygon.strictlyConvex_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.strictlyConvex_of

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.rotate

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.isSimple

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_eq_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_eq_fan

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.signedArea2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.signedArea2_pos

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.isCCW

/-- info: 'ComputationalGeometry.hullChains_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hullChains_facts

/-- info: 'ComputationalGeometry.orient_chord_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_chord_nonpos

/-- info: 'ComputationalGeometry.orient_chord_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_chord_nonneg

/-- info: 'ComputationalGeometry.nodup_of_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.nodup_of_chains

/-- info: 'ComputationalGeometry.monotoneChainI_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.monotoneChainI_nodup

/-- info: 'ComputationalGeometry.toRawPolygon_injective_of_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.toRawPolygon_injective_of_nodup

/-- info: 'ComputationalGeometry.monotoneChainI_strictlyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.monotoneChainI_strictlyConvex

/-- info: 'ComputationalGeometry.monotoneChainI_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.monotoneChainI_isSimple

/-- info: 'ComputationalGeometry.monotoneChainI_isCCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.monotoneChainI_isCCW

/-- info: 'ComputationalGeometry.RawPolygon.sideCount_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.sideCount_fan

/-- info: 'ComputationalGeometry.RawPolygon.isTriangulation_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isTriangulation_fan

/-- info: 'ComputationalGeometry.RawPolygon.mem_fan_of_mem_halfPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.mem_fan_of_mem_halfPlanes

/-- info: 'ComputationalGeometry.RawPolygon.region_eq_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.region_eq_convexHull

/-- info: 'ComputationalGeometry.region_monotoneChainI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.region_monotoneChainI

/-- info: 'ComputationalGeometry.three_le_monotoneChainI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.three_le_monotoneChainI_iff

/-- info: 'ComputationalGeometry.orient_affineCombination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_affineCombination

/-- info: 'ComputationalGeometry.interior_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.interior_halfPlane

/-- info: 'ComputationalGeometry.RawPolygon.mem_edge_of_orient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.mem_edge_of_orient_eq_zero

/-- info: 'ComputationalGeometry.RawPolygon.interior_convexHull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.interior_convexHull_eq

/-- info: 'ComputationalGeometry.RawPolygon.onBoundary_iff_mem_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.onBoundary_iff_mem_frontier

/-- info: 'ComputationalGeometry.RawPolygon.openRegion_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.openRegion_eq_interior

/-- info: 'ComputationalGeometry.onBoundary_monotoneChainI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.onBoundary_monotoneChainI_iff

/-- info: 'ComputationalGeometry.openRegion_monotoneChainI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.openRegion_monotoneChainI

/-- info: 'ComputationalGeometry.RawPolygon.supportFn_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.supportFn_pos

/-- info: 'ComputationalGeometry.RawPolygon.vertex_notMem_convexHull_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.vertex_notMem_convexHull_sdiff

/-- info: 'ComputationalGeometry.RawPolygon.eq_of_supportFn_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.eq_of_supportFn_eq_zero

/-- info: 'ComputationalGeometry.RawPolygon.extremePoints_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.extremePoints_convexHull

/-- info: 'ComputationalGeometry.extremePoints_monotoneChainI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.extremePoints_monotoneChainI

/-- info: 'ComputationalGeometry.mem_monotoneChainI_iff_extreme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_monotoneChainI_iff_extreme

/-- info: 'ComputationalGeometry.cramer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cramer_eq

/-- info: 'ComputationalGeometry.cramer_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cramer_unique

/-- info: 'ComputationalGeometry.inter_of_cross_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inter_of_cross_ne_zero

/-- info: 'ComputationalGeometry.disjoint_of_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.disjoint_of_parallel

/-- info: 'ComputationalGeometry.eq_lineMap_of_orient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.eq_lineMap_of_orient_eq_zero

/-- info: 'ComputationalGeometry.inter_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inter_collinear

/-- info: 'ComputationalGeometry.segInterCore_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.segInterCore_toSet

/-- info: 'ComputationalGeometry.segInterQ_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.segInterQ_toSet

/-- info: 'ComputationalGeometry.segInterQ_overlap_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.segInterQ_overlap_ne

/-- info: 'ComputationalGeometry.orient_clipCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_clipCross

/-- info: 'ComputationalGeometry.clipCross_mem_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.clipCross_mem_segment

/-- info: 'ComputationalGeometry.clipCross_segment_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.clipCross_segment_left

/-- info: 'ComputationalGeometry.clipCross_segment_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.clipCross_segment_right

/-- info: 'ComputationalGeometry.convexHull_inter_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHull_inter_halfPlane

/-- info: 'ComputationalGeometry.clipCrossQ_toPoint2D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.clipCrossQ_toPoint2D

/-- info: 'ComputationalGeometry.ptSetQ_clipQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ptSetQ_clipQ

/-- info: 'ComputationalGeometry.convexHull_clipQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHull_clipQ

/-- info: 'ComputationalGeometry.convexHull_clipManyQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHull_clipManyQ

/-- info: 'ComputationalGeometry.halfPlanes_eq_ringEdgesQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.halfPlanes_eq_ringEdgesQ

/-- info: 'ComputationalGeometry.convexHull_clipManyQ_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHull_clipManyQ_ring

/-- info: 'ComputationalGeometry.PolygonWithHoles.isClosed_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.isClosed_region

/-- info: 'ComputationalGeometry.PolygonWithHoles.isOpen_openRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.isOpen_openRegion

/-- info: 'ComputationalGeometry.PolygonWithHoles.openRegion_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.openRegion_subset_region

/-- info: 'ComputationalGeometry.PolygonalDomain.isClosed_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonalDomain.isClosed_region

/-- info: 'ComputationalGeometry.IPolygonWithHoles.mem_openRegion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IPolygonWithHoles.mem_openRegion_iff

/-- info: 'ComputationalGeometry.IPolygonWithHoles.mem_region_iff_inRegionHolesI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IPolygonWithHoles.mem_region_iff_inRegionHolesI

/-- info: 'ComputationalGeometry.IPolygonWithHoles.rfc7946Oriented_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IPolygonWithHoles.rfc7946Oriented_spec

/-- info: 'ComputationalGeometry.mem_region_iff_inDomainI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_region_iff_inDomainI

/-- info: 'ComputationalGeometry.RegionExpr.memI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RegionExpr.memI_iff

/-- info: 'ComputationalGeometry.DCEL.checkDCEL_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.DCEL.checkDCEL_iff

/-- info: 'ComputationalGeometry.DCEL.origin_twin_prev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.DCEL.origin_twin_prev

/-- info: 'ComputationalGeometry.DCEL.even_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.DCEL.even_card

/-- info: 'ComputationalGeometry.emptyCircle_of_mem_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.emptyCircle_of_mem_voronoiCell

/-- info: 'ComputationalGeometry.emptyCircle_iff_voronoi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.emptyCircle_iff_voronoi

/-- info: 'ComputationalGeometry.mem_indexTriples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_indexTriples

/-- info: 'ComputationalGeometry.checkDelaunayI_delaunayBruteI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkDelaunayI_delaunayBruteI

/-- info: 'ComputationalGeometry.mem_delaunayBruteI_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_delaunayBruteI_iff

/-- info: 'ComputationalGeometry.orient3d_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_def

/-- info: 'ComputationalGeometry.orient3d_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_eq_det

/-- info: 'ComputationalGeometry.orient3d_swap₁₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_swap₁₂

/-- info: 'ComputationalGeometry.orient3d_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_rotate

/-- info: 'ComputationalGeometry.orient3d_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_cycle

/-- info: 'ComputationalGeometry.orient3d_add_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_add_vec

/-- info: 'ComputationalGeometry.orient3d_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_lineMap

/-- info: 'ComputationalGeometry.continuous_orient3d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.continuous_orient3d

/-- info: 'ComputationalGeometry.orient3d_eq_inner_cross3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_eq_inner_cross3

/-- info: 'ComputationalGeometry.orient3d_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_origin

/-- info: 'ComputationalGeometry.orient3d_origin_eq_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_origin_eq_triple

/-- info: 'ComputationalGeometry.orient3d_origin_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_origin_eq_inner

/-- info: 'ComputationalGeometry.orient3d_ne_zero_iff_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_ne_zero_iff_affineIndependent

/-- info: 'ComputationalGeometry.coplanar_iff_not_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.coplanar_iff_not_affineIndependent

/-- info: 'ComputationalGeometry.orient3d_eq_zero_iff_coplanar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_eq_zero_iff_coplanar

/-- info: 'ComputationalGeometry.plane_eq_affineSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.plane_eq_affineSpan

/-- info: 'ComputationalGeometry.plane_eq_affineSpan_of_not_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.plane_eq_affineSpan_of_not_collinear

/-- info: 'ComputationalGeometry.plane_eq_univ_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.plane_eq_univ_of_collinear

/-- info: 'ComputationalGeometry.convex_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convex_halfSpace

/-- info: 'ComputationalGeometry.convex_openHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convex_openHalfSpace

/-- info: 'ComputationalGeometry.convex_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convex_plane

/-- info: 'ComputationalGeometry.isClosed_halfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isClosed_halfSpace

/-- info: 'ComputationalGeometry.isOpen_openHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isOpen_openHalfSpace

/-- info: 'ComputationalGeometry.orient3d_toPoint3D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_toPoint3D

/-- info: 'ComputationalGeometry.coplanar_iff_coplanarI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.coplanar_iff_coplanarI

/-- info: 'ComputationalGeometry.affineIndependent_iff_coplanarI_eq_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.affineIndependent_iff_coplanarI_eq_false

/-- info: 'ComputationalGeometry.orient3d_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_sum

/-- info: 'ComputationalGeometry.orient3d_smul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_smul_sum

/-- info: 'ComputationalGeometry.bary_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.bary_sum

/-- info: 'ComputationalGeometry.bary_smul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.bary_smul_sum

/-- info: 'ComputationalGeometry.mem_convexHull_iff_tetraContainsTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexHull_iff_tetraContainsTest

/-- info: 'ComputationalGeometry.tetraContainsTest_iff_tetraContainsTestI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.tetraContainsTest_iff_tetraContainsTestI

/-- info: 'ComputationalGeometry.mem_convexHull_iff_tetraContainsTestI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexHull_iff_tetraContainsTestI

/-- info: 'ComputationalGeometry.insphere_eq_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_eq_det

/-- info: 'ComputationalGeometry.insphere_add_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_add_vec

/-- info: 'ComputationalGeometry.insphere_eq_of_dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_eq_of_dist_eq

/-- info: 'ComputationalGeometry.exists_circumsphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circumsphere

/-- info: 'ComputationalGeometry.insphere_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_pos_iff

/-- info: 'ComputationalGeometry.insphere_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_eq_zero_iff

/-- info: 'ComputationalGeometry.insphere_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_neg_iff

/-- info: 'ComputationalGeometry.insphere_eq_zero_of_cospherical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_eq_zero_of_cospherical

/-- info: 'ComputationalGeometry.insphere_eq_zero_iff_cospherical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_eq_zero_iff_cospherical

/-- info: 'ComputationalGeometry.insphere_toPoint3D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.insphere_toPoint3D

/-- info: 'ComputationalGeometry.mem_convexHull_triple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexHull_triple_iff

/-- info: 'ComputationalGeometry.mtDet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mtDet_eq

/-- info: 'ComputationalGeometry.mt_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mt_solves

/-- info: 'ComputationalGeometry.mt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mt_unique

/-- info: 'ComputationalGeometry.rayHitsTriangle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rayHitsTriangle_iff

/-- info: 'ComputationalGeometry.orient3d_along_of_mtDet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_along_of_mtDet_eq_zero

/-- info: 'ComputationalGeometry.not_rayHits_of_mtDet_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_rayHits_of_mtDet_eq_zero

/-- info: 'ComputationalGeometry.mtDetQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mtDetQ_cast

/-- info: 'ComputationalGeometry.mtTQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mtTQ_cast

/-- info: 'ComputationalGeometry.mtUQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mtUQ_cast

/-- info: 'ComputationalGeometry.mtVQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mtVQ_cast

/-- info: 'ComputationalGeometry.rayHitsTriangle_iff_rayHitsTriangleQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rayHitsTriangle_iff_rayHitsTriangleQ

/-- info: 'ComputationalGeometry.IBox.intersects_iff_overlapTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IBox.intersects_iff_overlapTest

/-- info: 'ComputationalGeometry.IBox.intersects_iff_overlap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IBox.intersects_iff_overlap

/-- info: 'ComputationalGeometry.mem_bbox' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_bbox

/-- info: 'ComputationalGeometry.bbox_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.bbox_least

/-- info: 'ComputationalGeometry.bbox_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.bbox_subset

/-- info: 'ComputationalGeometry.IBox.mem_toSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IBox.mem_toSet_iff

/-- info: 'ComputationalGeometry.Icc_inter_Icc_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Icc_inter_Icc_nonempty_iff

/-- info: 'ComputationalGeometry.IBox.toSet_inter_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IBox.toSet_inter_nonempty_iff

/-- info: 'ComputationalGeometry.not_intersect_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_intersect_of_pos

/-- info: 'ComputationalGeometry.not_intersect_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_intersect_of_neg

/-- info: 'ComputationalGeometry.not_intersect_of_pos'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_intersect_of_pos'

/-- info: 'ComputationalGeometry.not_intersect_of_neg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_intersect_of_neg'

/-- info: 'ComputationalGeometry.not_intersect_of_separatedI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_intersect_of_separatedI

/-- info: 'ComputationalGeometry.kuhn_orient3dI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.kuhn_orient3dI

/-- info: 'ComputationalGeometry.kuhn_sum_orient3dI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.kuhn_sum_orient3dI

/-- info: 'ComputationalGeometry.cube_eq_iUnion_kuhn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cube_eq_iUnion_kuhn

/-- info: 'ComputationalGeometry.childDigitD_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.childDigitD_eq_sum

/-- info: 'ComputationalGeometry.childDigitD_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.childDigitD_bit

/-- info: 'ComputationalGeometry.mortonD_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_lt

/-- info: 'ComputationalGeometry.decodeD_mortonD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.decodeD_mortonD

/-- info: 'ComputationalGeometry.mortonD_decodeD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_decodeD

/-- info: 'ComputationalGeometry.mortonD_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_inj

/-- info: 'ComputationalGeometry.mortonEquivD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonEquivD

/-- info: 'ComputationalGeometry.mortonD_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_add

/-- info: 'ComputationalGeometry.mortonD_div_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_div_pow

/-- info: 'ComputationalGeometry.mortonD_mod_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_mod_pow

/-- info: 'ComputationalGeometry.mem_cell_iff_mortonD_mem_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_cell_iff_mortonD_mem_Ico

/-- info: 'ComputationalGeometry.mem_cell_of_mem_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_cell_of_mem_Ico

/-- info: 'ComputationalGeometry.mem_mortonCellQueryD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_mortonCellQueryD

/-- info: 'ComputationalGeometry.childDigitD_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.childDigitD_two

/-- info: 'ComputationalGeometry.mortonD_two_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_two_succ

/-- info: 'ComputationalGeometry.mortonD_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_one

/-- info: 'ComputationalGeometry.mortonD_adjacent_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_adjacent_far

/-- info: 'ComputationalGeometry.mortonD_consecutive_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mortonD_consecutive_far

/-- info: 'ComputationalGeometry.not_mortonD_consecutive_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_mortonD_consecutive_adjacent

/-- info: 'ComputationalGeometry.OCell.mem_parent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.mem_parent

/-- info: 'ComputationalGeometry.OCell.child_parent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.child_parent

/-- info: 'ComputationalGeometry.OCell.mem_children_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.mem_children_iff

/-- info: 'ComputationalGeometry.OCell.mem_iff_exists_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.mem_iff_exists_child

/-- info: 'ComputationalGeometry.OCell.children_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.children_disjoint

/-- info: 'ComputationalGeometry.OCell.length_children' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.length_children

/-- info: 'ComputationalGeometry.OCell.children_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.children_nodup

/-- info: 'ComputationalGeometry.OCell.contains_iff_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.contains_iff_subset

/-- info: 'ComputationalGeometry.OCell.mem_iff_code_mem_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.mem_iff_code_mem_Ico

/-- info: 'ComputationalGeometry.OCell.contains_iff_code_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.contains_iff_code_prefix

/-- info: 'ComputationalGeometry.OCell.code_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.OCell.code_child

/-- info: 'ComputationalGeometry.KdTreeD.mem_rangeQuery_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTreeD.mem_rangeQuery_iff

/-- info: 'ComputationalGeometry.KdTreeD.inv_build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTreeD.inv_build

/-- info: 'ComputationalGeometry.KdTreeD.elems_build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTreeD.elems_build

/-- info: 'ComputationalGeometry.KdTreeD.mem_rangeQuery_build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTreeD.mem_rangeQuery_build

/-- info: 'ComputationalGeometry.KdTreeD.axesCycle_build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.KdTreeD.axesCycle_build

/-- info: 'ComputationalGeometry.PRTree.mem_rangeQuery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PRTree.mem_rangeQuery_iff

/-- info: 'ComputationalGeometry.PRTree.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PRTree.build_spec

/-- info: 'ComputationalGeometry.PRTree.mem_rangeQuery_build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PRTree.mem_rangeQuery_build

/-- info: 'ComputationalGeometry.orient_eq_orientN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_eq_orientN

/-- info: 'ComputationalGeometry.orient3d_eq_orientN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_eq_orientN

/-- info: 'ComputationalGeometry.mem_S2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_S2_iff

/-- info: 'ComputationalGeometry.orientS_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientS_antipodal

/-- info: 'ComputationalGeometry.arc_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.arc_antipodal

/-- info: 'ComputationalGeometry.gnomonic_gnomonicInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_gnomonicInv

/-- info: 'ComputationalGeometry.gnomonicInv_gnomonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonicInv_gnomonic

/-- info: 'ComputationalGeometry.gnomonic_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_injOn

/-- info: 'ComputationalGeometry.gnomonic_image_upperHemi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_image_upperHemi

/-- info: 'ComputationalGeometry.orient_gnomonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_gnomonic

/-- info: 'ComputationalGeometry.orient_gnomonic_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_gnomonic_pos_iff

/-- info: 'ComputationalGeometry.gnomonic_image_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_image_arc

/-- info: 'ComputationalGeometry.arc_subset_upperHemi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.arc_subset_upperHemi

/-- info: 'ComputationalGeometry.gnomonic_image_arc_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_image_arc_inter

/-- info: 'ComputationalGeometry.arc_inter_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.arc_inter_nonempty_iff

/-- info: 'ComputationalGeometry.proj_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.proj_embed

/-- info: 'ComputationalGeometry.orient3d_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_embed

/-- info: 'ComputationalGeometry.orient3d_embed_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient3d_embed_eq_zero

/-- info: 'ComputationalGeometry.radial_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.radial_mem

/-- info: 'ComputationalGeometry.orientS_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientS_radial

/-- info: 'ComputationalGeometry.stereoS2_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.stereoS2_source

/-- info: 'ComputationalGeometry.stereoS2_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.stereoS2_target

/-- info: 'ComputationalGeometry.not_exists_continuous_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_exists_continuous_surjective

/-- info: 'ComputationalGeometry.gnomonic_image_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_image_segment

/-- info: 'ComputationalGeometry.gnomonic_image_sphHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_image_sphHull

/-- info: 'ComputationalGeometry.sphVoronoiCell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sphVoronoiCell_eq

/-- info: 'ComputationalGeometry.gnomonic_image_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_image_inter

/-- info: 'ComputationalGeometry.intersectsS2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersectsS2_iff

/-- info: 'ComputationalGeometry.intersectsS2_arc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersectsS2_arc_iff

/-- info: 'ComputationalGeometry.intersectsS2_arc_iff_intersectTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersectsS2_arc_iff_intersectTest

/-- info: 'ComputationalGeometry.orientS_smul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientS_smul_sum

/-- info: 'ComputationalGeometry.ne_zero_of_mem_S2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ne_zero_of_mem_S2

/-- info: 'ComputationalGeometry.sphTriangle_subset_upperHemi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sphTriangle_subset_upperHemi

/-- info: 'ComputationalGeometry.orientS_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientS_nonneg_iff

/-- info: 'ComputationalGeometry.isCCW_gnomonicTri_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isCCW_gnomonicTri_iff

/-- info: 'ComputationalGeometry.mem_sphTriangle_iff_containsTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_sphTriangle_iff_containsTest

/-- info: 'ComputationalGeometry.mem_sphTriangle_iff_mem_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_sphTriangle_iff_mem_toSet

/-- info: 'ComputationalGeometry.gnomonic_image_sphTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_image_sphTriangle

/-- info: 'ComputationalGeometry.sphTriangle_eq_sphHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sphTriangle_eq_sphHull

/-- info: 'ComputationalGeometry.not_sphTriangle_subset_upperHemi_of_cw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_sphTriangle_subset_upperHemi_of_cw

/-- info: 'ComputationalGeometry.gnomonic_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gnomonic_neg

/-- info: 'ComputationalGeometry.not_intersectsS2_iff_of_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_intersectsS2_iff_of_antipodal

/-- info: 'ComputationalGeometry.not_intersectsS2_iff_of_equator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_intersectsS2_iff_of_equator
/-- info: 'ComputationalGeometry.heilbronnArea_eq_orient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.heilbronnArea_eq_orient

/-- info: 'ComputationalGeometry.heilbronnArea_toPoint2D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.heilbronnArea_toPoint2D

/-- info: 'ComputationalGeometry.heilbronnArea_perm₁₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.heilbronnArea_perm₁₂

/-- info: 'ComputationalGeometry.heilbronnArea_perm₂₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.heilbronnArea_perm₂₃

/-- info: 'ComputationalGeometry.volume_unitSquareSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_unitSquareSet

/-- info: 'ComputationalGeometry.volume_stdTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_stdTriangle

/-- info: 'ComputationalGeometry.volume_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_toSet

/-- info: 'ComputationalGeometry.volume_interior_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_interior_of_convex

/-- info: 'ComputationalGeometry.sum_volume_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_volume_le

/-- info: 'ComputationalGeometry.sum_area_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_area_le

/-- info: 'ComputationalGeometry.exists_area_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_area_le

/-- info: 'ComputationalGeometry.orient_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_trans

/-- info: 'ComputationalGeometry.lexAfter_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lexAfter_of_between

/-- info: 'ComputationalGeometry.exists_lexMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_lexMin

/-- info: 'ComputationalGeometry.distinct_of_noThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.distinct_of_noThree

/-- info: 'ComputationalGeometry.angRank_lt_angRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.angRank_lt_angRank

/-- info: 'ComputationalGeometry.angRank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.angRank_lt

/-- info: 'ComputationalGeometry.exists_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_fan

/-- info: 'ComputationalGeometry.exists_small_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_small_triangle

/-- info: 'ComputationalGeometry.Heilbronn.unitTriangle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.unitTriangle_eq

/-- info: 'ComputationalGeometry.Heilbronn.volume_unitSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.volume_unitSquare

/-- info: 'ComputationalGeometry.Heilbronn.volume_unitTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.volume_unitTriangle

/-- info: 'ComputationalGeometry.Heilbronn.convex_unitSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.convex_unitSquare

/-- info: 'ComputationalGeometry.Heilbronn.convex_unitTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.convex_unitTriangle

/-- info: 'ComputationalGeometry.Heilbronn.upperBound_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.upperBound_of_convex

/-- info: 'ComputationalGeometry.Heilbronn.square_upperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upperBound

/-- info: 'ComputationalGeometry.Heilbronn.triangle_upperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_upperBound

/-- info: 'ComputationalGeometry.isSpread3_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isSpread3_comp_perm

/-- info: 'ComputationalGeometry.IsSpread3.of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSpread3.of_succ

/-- info: 'ComputationalGeometry.IsSpread3.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSpread3.map

/-- info: 'ComputationalGeometry.triples3_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.triples3_nonempty

/-- info: 'ComputationalGeometry.isSpread3_minScore3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isSpread3_minScore3

/-- info: 'ComputationalGeometry.le_minScore3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.le_minScore3

/-- info: 'ComputationalGeometry.continuous_minScore3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.continuous_minScore3

/-- info: 'ComputationalGeometry.exists_optimal3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_optimal3

/-- info: 'ComputationalGeometry.Heilbronn.isSpread_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.isSpread_iff

/-- info: 'ComputationalGeometry.Heilbronn.continuous_heilbronnArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.continuous_heilbronnArea

/-- info: 'ComputationalGeometry.Heilbronn.isCompact_unitTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.isCompact_unitTriangle

/-- info: 'ComputationalGeometry.Heilbronn.isCompact_unitSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.isCompact_unitSquare

/-- info: 'ComputationalGeometry.Heilbronn.exists_optimal_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.exists_optimal_square

/-- info: 'ComputationalGeometry.Heilbronn.exists_optimal_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.exists_optimal_triangle

/-- info: 'ComputationalGeometry.Heilbronn.isSpread_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.isSpread_comp_perm

/-- info: 'ComputationalGeometry.Heilbronn.LowerBound.of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.LowerBound.of_succ

/-- info: 'ComputationalGeometry.Heilbronn.UpperBound.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.UpperBound.succ

/-- info: 'ComputationalGeometry.Heilbronn.isSpread_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.isSpread_reflect

/-- info: 'ComputationalGeometry.Heilbronn.isSpread_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.isSpread_swap

/-- info: 'ComputationalGeometry.orient_plucker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_plucker

/-- info: 'ComputationalGeometry.orient_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_four

/-- info: 'ComputationalGeometry.not_all_same_sign_of_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_all_same_sign_of_sum_eq_zero

/-- info: 'ComputationalGeometry.plucker_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.plucker_signs

/-- info: 'ComputationalGeometry.orderType_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orderType_comp

/-- info: 'ComputationalGeometry.orderType_swap₁₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orderType_swap₁₂

/-- info: 'ComputationalGeometry.orderType_swap₂₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orderType_swap₂₃

/-- info: 'ComputationalGeometry.orient_linear_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_linear_map

/-- info: 'ComputationalGeometry.orderType_map_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orderType_map_pos

/-- info: 'ComputationalGeometry.orderType_map_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orderType_map_neg

/-- info: 'ComputationalGeometry.orderType_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orderType_translate

/-- info: 'ComputationalGeometry.orderType_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orderType_scale

/-- info: 'ComputationalGeometry.mem_toSet_iff_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_toSet_iff_signs

/-- info: 'ComputationalGeometry.mem_convexHull_iff_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexHull_iff_signs

/-- info: 'ComputationalGeometry.intersects_seg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersects_seg_iff

/-- info: 'ComputationalGeometry.four_sign_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.four_sign_core

/-- info: 'ComputationalGeometry.convexPosition4_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexPosition4_iff

/-- info: 'ComputationalGeometry.sg_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sg_neg

/-- info: 'ComputationalGeometry.sg_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sg_mul

/-- info: 'ComputationalGeometry.gp_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gp_bool

/-- info: 'ComputationalGeometry.gp_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gp_of

/-- info: 'ComputationalGeometry.neg_of_sg_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.neg_of_sg_ne

/-- info: 'ComputationalGeometry.cross_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cross_of

/-- info: 'ComputationalGeometry.klein_bool' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.klein_bool

/-- info: 'ComputationalGeometry.klein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.klein

/-- info: 'ComputationalGeometry.mem_crossingPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_crossingPairs

/-- info: 'ComputationalGeometry.crossings_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_ge_one

/-- info: 'ComputationalGeometry.cross_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cross_avoiding

/-- info: 'ComputationalGeometry.card_avoid_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_avoid_le

/-- info: 'ComputationalGeometry.crossings_six_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_six_ge_three

/-- info: 'ComputationalGeometry.mem_convexQuads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexQuads

/-- info: 'ComputationalGeometry.quad_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.quad_iff

/-- info: 'ComputationalGeometry.crossings_eq_card_convexQuads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_eq_card_convexQuads

/-- info: 'ComputationalGeometry.crossings_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_succAbove

/-- info: 'ComputationalGeometry.card_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_avoid

/-- info: 'ComputationalGeometry.sum_crossings_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_crossings_succAbove

/-- info: 'ComputationalGeometry.crossings_lower_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_lower_succ

/-- info: 'ComputationalGeometry.crossings_seven_ge_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_seven_ge_seven

/-- info: 'ComputationalGeometry.collinear_iff_orientI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.collinear_iff_orientI

/-- info: 'ComputationalGeometry.NoThreeInLine.subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.NoThreeInLine.subset

/-- info: 'ComputationalGeometry.gridCollinear_of_row' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gridCollinear_of_row

/-- info: 'ComputationalGeometry.NoThreeInLine.card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.NoThreeInLine.card_le

/-- info: 'ComputationalGeometry.NoThreeInLine.image_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.NoThreeInLine.image_symm

/-- info: 'ComputationalGeometry.gridCollinear_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.gridCollinear_rot

/-- info: 'ComputationalGeometry.exists_angular_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_angular_order

/-- info: 'ComputationalGeometry.exists_fan_pocket_or_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_fan_pocket_or_convex

/-- info: 'ComputationalGeometry.exists_small_triangle_or_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_small_triangle_or_convex

/-- info: 'ComputationalGeometry.Heilbronn.square_le_of_not_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_le_of_not_convex

/-- info: 'ComputationalGeometry.l1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.l1_nonneg

/-- info: 'ComputationalGeometry.abs_cross_le_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.abs_cross_le_l1

/-- info: 'ComputationalGeometry.exists_small_ear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_small_ear

/-- info: 'ComputationalGeometry.four_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.four_convex

/-- info: 'ComputationalGeometry.chain_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.chain_convex

/-- info: 'ComputationalGeometry.no_valley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.no_valley

/-- info: 'ComputationalGeometry.sum_abs_sub_of_no_valley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_abs_sub_of_no_valley

/-- info: 'ComputationalGeometry.rotSeq_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rotSeq_convex

/-- info: 'ComputationalGeometry.sum_abs_lf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_abs_lf_eq

/-- info: 'ComputationalGeometry.l1_perimeter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.l1_perimeter_eq

/-- info: 'ComputationalGeometry.l1_perimeter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.l1_perimeter_le

/-- info: 'ComputationalGeometry.StrictlyConvexSeq.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.StrictlyConvexSeq.injective

/-- info: 'ComputationalGeometry.ConvexChain.exists_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ConvexChain.exists_seq

/-- info: 'ComputationalGeometry.fin_three_consecutive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.fin_three_consecutive

/-- info: 'ComputationalGeometry.exists_small_triangle_of_convexChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_small_triangle_of_convexChain

/-- info: 'ComputationalGeometry.Heilbronn.le_of_not_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.le_of_not_convex

/-- info: 'ComputationalGeometry.Heilbronn.le_of_convexChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.le_of_convexChain

/-- info: 'ComputationalGeometry.Heilbronn.unitTriangle_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.unitTriangle_subset

/-- info: 'ComputationalGeometry.Heilbronn.square_upperBound_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upperBound_sub_one

/-- info: 'ComputationalGeometry.Heilbronn.triangle_upperBound_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_upperBound_sub_one

/-- info: 'ComputationalGeometry.orient_trans_nonstrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_trans_nonstrict

/-- info: 'ComputationalGeometry.nxt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.nxt_spec

/-- info: 'ComputationalGeometry.prv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.prv_spec

/-- info: 'ComputationalGeometry.nxt_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.nxt_erase

/-- info: 'ComputationalGeometry.mem_tri_of_ccw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_tri_of_ccw

/-- info: 'ComputationalGeometry.reflex_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.reflex_mem

/-- info: 'ComputationalGeometry.pocket_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.pocket_disjoint

/-- info: 'ComputationalGeometry.nxt_prv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.nxt_prv

/-- info: 'ComputationalGeometry.prv_of_nxt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.prv_of_nxt

/-- info: 'ComputationalGeometry.cover_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cover_erase

/-- info: 'ComputationalGeometry.pocket_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.pocket_cover

/-- info: 'ComputationalGeometry.exists_mem_interior_of_ccw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_mem_interior_of_ccw

/-- info: 'ComputationalGeometry.q_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.q_ne

/-- info: 'ComputationalGeometry.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.scan

/-- info: 'ComputationalGeometry.nxt_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.nxt_range

/-- info: 'ComputationalGeometry.scanInv_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.scanInv_fan

/-- info: 'ComputationalGeometry.StrictlyConvexSeq.not_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.StrictlyConvexSeq.not_mem_convexHull

/-- info: 'ComputationalGeometry.nxt_orderEmb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.nxt_orderEmb

/-- info: 'ComputationalGeometry.hullCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hullCount_eq

/-- info: 'ComputationalGeometry.exists_triangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_triangulation

/-- info: 'ComputationalGeometry.exists_small_triangle_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_small_triangle_hull

/-- info: 'ComputationalGeometry.Heilbronn.le_of_hullCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.le_of_hullCount

/-- info: 'ComputationalGeometry.noThreeCollinear_of_gpI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.noThreeCollinear_of_gpI

/-- info: 'ComputationalGeometry.intersects_iff_sepI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.intersects_iff_sepI

/-- info: 'ComputationalGeometry.crossings_eq_countI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_eq_countI

/-- info: 'ComputationalGeometry.exists_five_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_five_le_one

/-- info: 'ComputationalGeometry.exists_six_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_six_le_three

/-- info: 'ComputationalGeometry.exists_seven_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_seven_le_nine

/-- info: 'ComputationalGeometry.Heilbronn.triangle_lowerBound_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_lowerBound_4

/-- info: 'ComputationalGeometry.Heilbronn.area_le_of_unitTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.area_le_of_unitTriangle

/-- info: 'ComputationalGeometry.Heilbronn.triangle_le_of_mem_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_le_of_mem_triangle

/-- info: 'ComputationalGeometry.tri_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.tri_split

/-- info: 'ComputationalGeometry.cover_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cover_step

/-- info: 'ComputationalGeometry.noReflex_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.noReflex_convex

/-- info: 'ComputationalGeometry.fanCover_of_mem_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.fanCover_of_mem_hull

/-- info: 'ComputationalGeometry.ne_of_ccw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ne_of_ccw

/-- info: 'ComputationalGeometry.exists_triangulation_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_triangulation_complete

/-- info: 'ComputationalGeometry.triOf_toSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.triOf_toSet_eq

/-- info: 'ComputationalGeometry.mem_convexHull_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexHull_face

/-- info: 'ComputationalGeometry.orient_eq_zero_of_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_eq_zero_of_level

/-- info: 'ComputationalGeometry.exists_separating_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_separating_line

/-- info: 'ComputationalGeometry.inter_eq_convexHull_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inter_eq_convexHull_shared

/-- info: 'ComputationalGeometry.inter_eq_convexHull_shared_of_local_general_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inter_eq_convexHull_shared_of_local_general_position

/-- info: 'ComputationalGeometry.inter_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inter_trichotomy

/-- info: 'ComputationalGeometry.exists_triangulation_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_triangulation_full

/-- info: 'ComputationalGeometry.leftCount_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftCount_swap

/-- info: 'ComputationalGeometry.leftCount_add_leftCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftCount_add_leftCount

/-- info: 'ComputationalGeometry.two_mul_edgeLevel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.two_mul_edgeLevel_le

/-- info: 'ComputationalGeometry.leftCount_mul_leftCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftCount_mul_leftCount

/-- info: 'ComputationalGeometry.sum_ek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_ek

/-- info: 'ComputationalGeometry.two_mul_ek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.two_mul_ek

/-- info: 'ComputationalGeometry.leftCount_of_orient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftCount_of_orient_iff

/-- info: 'ComputationalGeometry.ek_of_orient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_of_orient_iff

/-- info: 'ComputationalGeometry.ek_of_orient_iff_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_of_orient_iff_neg

/-- info: 'ComputationalGeometry.ek_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_comp_equiv

/-- info: 'ComputationalGeometry.ek_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_affine

/-- info: 'ComputationalGeometry.convexPosition4_iff_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexPosition4_iff_products

/-- info: 'ComputationalGeometry.sep_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sep_count

/-- info: 'ComputationalGeometry.sorted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sorted_eq

/-- info: 'ComputationalGeometry.card_sortedQuads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_sortedQuads

/-- info: 'ComputationalGeometry.ent_cand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ent_cand

/-- info: 'ComputationalGeometry.cand_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cand_injective

/-- info: 'ComputationalGeometry.exists_cand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_cand

/-- info: 'ComputationalGeometry.card_sepTuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_sepTuples

/-- info: 'ComputationalGeometry.sepTuples_eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sepTuples_eq_biUnion

/-- info: 'ComputationalGeometry.disjoint_cand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.disjoint_cand

/-- info: 'ComputationalGeometry.sep_count_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sep_count_points

/-- info: 'ComputationalGeometry.card_sep_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_sep_quad

/-- info: 'ComputationalGeometry.crossings_add_sum_ek' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_add_sum_ek

/-- info: 'ComputationalGeometry.three_le_hullCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.three_le_hullCount

/-- info: 'ComputationalGeometry.leftCount_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftCount_eq_zero_iff

/-- info: 'ComputationalGeometry.edgeLevel_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.edgeLevel_eq_zero_iff

/-- info: 'ComputationalGeometry.not_isHullEdge_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_isHullEdge_both

/-- info: 'ComputationalGeometry.isHullEdge_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isHullEdge_unique

/-- info: 'ComputationalGeometry.crossL_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossL_apply

/-- info: 'ComputationalGeometry.not_mem_convexHull_of_isHullEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_mem_convexHull_of_isHullEdge

/-- info: 'ComputationalGeometry.angle_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.angle_trans

/-- info: 'ComputationalGeometry.exists_sep_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_sep_functional

/-- info: 'ComputationalGeometry.exists_isHullEdge_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_isHullEdge_out

/-- info: 'ComputationalGeometry.exists_isHullEdge_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_isHullEdge_in

/-- info: 'ComputationalGeometry.ek_zero_eq_card_hullEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_zero_eq_card_hullEdges

/-- info: 'ComputationalGeometry.ek_zero_eq_hullCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_zero_eq_hullCount

/-- info: 'ComputationalGeometry.three_le_ek_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.three_le_ek_zero

/-- info: 'ComputationalGeometry.hullCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hullCount_le

/-- info: 'ComputationalGeometry.ek_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_eq_zero_of_lt

/-- info: 'ComputationalGeometry.leftCount_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftCount_succAbove

/-- info: 'ComputationalGeometry.noThreeCollinear_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.noThreeCollinear_succAbove

/-- info: 'ComputationalGeometry.hullCount_le_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hullCount_le_succAbove

/-- info: 'ComputationalGeometry.disjoint_loneEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.disjoint_loneEdges

/-- info: 'ComputationalGeometry.hullCount_succAbove_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hullCount_succAbove_le

/-- info: 'ComputationalGeometry.ek_one_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ek_one_bound

/-- info: 'ComputationalGeometry.ekLe_one_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ekLe_one_ge

/-- info: 'ComputationalGeometry.crossings_seven_ge_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_seven_ge_nine

/-- info: 'ComputationalGeometry.rectilinearCrossing_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rectilinearCrossing_seven

/-- info: 'ComputationalGeometry.Heilbronn.abs_det_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.abs_det_le_mul

/-- info: 'ComputationalGeometry.Heilbronn.side_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.side_bound

/-- info: 'ComputationalGeometry.Heilbronn.parallelogram_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.parallelogram_le

/-- info: 'ComputationalGeometry.Heilbronn.ear_le_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.ear_le_quarter

/-- info: 'ComputationalGeometry.Heilbronn.convex_quad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.convex_quad_le

/-- info: 'ComputationalGeometry.Heilbronn.inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.inner_le

/-- info: 'ComputationalGeometry.Heilbronn.le_of_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.le_of_spread

/-- info: 'ComputationalGeometry.Heilbronn.triangle_upperBound_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_upperBound_4

/-- info: 'ComputationalGeometry.Heilbronn.triangle_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_eq_4

/-- info: 'ComputationalGeometry.Heilbronn.triangle_convex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_convex_le

/-- info: 'ComputationalGeometry.Heilbronn.triangle_convex_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_convex_example

/-- info: 'ComputationalGeometry.lf_le_supportFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lf_le_supportFn

/-- info: 'ComputationalGeometry.supportFn_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.supportFn_le_iff

/-- info: 'ComputationalGeometry.supportFn_abs_sub_le_of_pointwise_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.supportFn_abs_sub_le_of_pointwise_close

/-- info: 'ComputationalGeometry.supportFn_eq_of_convexHull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.supportFn_eq_of_convexHull_eq

/-- info: 'ComputationalGeometry.lf_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lf_neg

/-- info: 'ComputationalGeometry.supportFn_eq_of_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.supportFn_eq_of_max

/-- info: 'ComputationalGeometry.widthFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.widthFn_eq

/-- info: 'ComputationalGeometry.widthFn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.widthFn_nonneg

/-- info: 'ComputationalGeometry.sum_abs_lf_eq_two_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_abs_lf_eq_two_width

/-- info: 'ComputationalGeometry.rect_perimeter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rect_perimeter_eq

/-- info: 'ComputationalGeometry.strictlyConvexSeq_perimeter_eq_integral_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.strictlyConvexSeq_perimeter_eq_integral_width

/-- info: 'ComputationalGeometry.widthFn_abs_sub_le_of_pointwise_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.widthFn_abs_sub_le_of_pointwise_close

/-- info: 'ComputationalGeometry.continuous_widthFn_trig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.continuous_widthFn_trig

/-- info: 'ComputationalGeometry.integral_width_abs_sub_le_of_pointwise_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.integral_width_abs_sub_le_of_pointwise_close

/-- info: 'ComputationalGeometry.strictlyConvexSeq_perimeter_abs_sub_le_of_pointwise_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.strictlyConvexSeq_perimeter_abs_sub_le_of_pointwise_close

/-- info: 'ComputationalGeometry.integral_rotated_l1_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.integral_rotated_l1_vector

/-- info: 'ComputationalGeometry.integral_rotated_l1_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.integral_rotated_l1_sum

/-- info: 'ComputationalGeometry.lf_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lf_eq_inner

/-- info: 'ComputationalGeometry.abs_lf_le_norm_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.abs_lf_le_norm_of_norm_eq_one

/-- info: 'ComputationalGeometry.rotated_coefficient_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rotated_coefficient_norms

/-- info: 'ComputationalGeometry.rotated_widthFn_le_two_mul_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rotated_widthFn_le_two_mul_radius

/-- info: 'ComputationalGeometry.strictlyConvexSeq_perimeter_le_two_pi_mul_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.strictlyConvexSeq_perimeter_le_two_pi_mul_radius

/-- info: 'ComputationalGeometry.mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_strip

/-- info: 'ComputationalGeometry.lf_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lf_add

/-- info: 'ComputationalGeometry.supportFn_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.supportFn_translate

/-- info: 'ComputationalGeometry.widthFn_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.widthFn_translate

/-- info: 'ComputationalGeometry.lf_matMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lf_matMap

/-- info: 'ComputationalGeometry.supportFn_matMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.supportFn_matMap

/-- info: 'ComputationalGeometry.widthFn_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.widthFn_rotate

/-- info: 'ComputationalGeometry.widthFn_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.widthFn_scale

/-- info: 'ComputationalGeometry.crossings_eight_ge_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_eight_ge_eighteen

/-- info: 'ComputationalGeometry.crossings_eight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.crossings_eight_eq

/-- info: 'ComputationalGeometry.Camera.rigid_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.rigid_comp

/-- info: 'ComputationalGeometry.Camera.rigid_inv_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.rigid_inv_left

/-- info: 'ComputationalGeometry.Camera.dot_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.dot_orthogonal

/-- info: 'ComputationalGeometry.Camera.dist_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.dist_rigid

/-- info: 'ComputationalGeometry.Camera.orient3d_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.orient3d_linear

/-- info: 'ComputationalGeometry.Camera.scale_not_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.scale_not_isometry

/-- info: 'ComputationalGeometry.Camera.shear_det_one_not_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.shear_det_one_not_isometry

/-- info: 'ComputationalGeometry.Camera.rotZ_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.rotZ_mul

/-- info: 'ComputationalGeometry.Camera.euler_gimbal_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.euler_gimbal_lock

/-- info: 'ComputationalGeometry.Camera.quaternion_double_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quaternion_double_cover

/-- info: 'ComputationalGeometry.Camera.epipolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.epipolar

/-- info: 'ComputationalGeometry.Camera.homography' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.homography

/-- info: 'ComputationalGeometry.Camera.eq_zero_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.eq_zero_of_smul_eq

/-- info: 'ComputationalGeometry.Camera.triangulation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.triangulation_unique

/-- info: 'ComputationalGeometry.Camera.pure_rotation_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.pure_rotation_depth

/-- info: 'ComputationalGeometry.Camera.image_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.image_scale

/-- info: 'ComputationalGeometry.Camera.image_similarity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.image_similarity

/-- info: 'ComputationalGeometry.Meshes.tetra_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Meshes.tetra_valid

/-- info: 'ComputationalGeometry.Meshes.octa_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Meshes.octa_valid

/-- info: 'ComputationalGeometry.Meshes.tetra_flipped' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Meshes.tetra_flipped

/-- info: 'ComputationalGeometry.Meshes.bowtie_not_manifold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Meshes.bowtie_not_manifold

/-- info: 'ComputationalGeometry.measurableSet_ordSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.measurableSet_ordSimplex

/-- info: 'ComputationalGeometry.volume_cubeV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_cubeV

/-- info: 'ComputationalGeometry.volume_ordSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_ordSimplex

/-- info: 'ComputationalGeometry.volume_ord_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_ord_one

/-- info: 'ComputationalGeometry.measurableSet_stdSimplexV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.measurableSet_stdSimplexV

/-- info: 'ComputationalGeometry.volume_stdSimplexV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_stdSimplexV

/-- info: 'ComputationalGeometry.stdTetra_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.stdTetra_eq

/-- info: 'ComputationalGeometry.volume_stdTetra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_stdTetra

/-- info: 'ComputationalGeometry.det_tripleLin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.det_tripleLin

/-- info: 'ComputationalGeometry.volume_tetrahedron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_tetrahedron

/-- info: 'ComputationalGeometry.volume_tetrahedron_signedVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_tetrahedron_signedVolume

/-- info: 'ComputationalGeometry.orientN_ne_zero_iff_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientN_ne_zero_iff_affineIndependent

/-- info: 'ComputationalGeometry.orientN_eq_zero_iff_not_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orientN_eq_zero_iff_not_affineIndependent

/-- info: 'ComputationalGeometry.measure_inter_eq_zero_of_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.measure_inter_eq_zero_of_sum_eq

/-- info: 'ComputationalGeometry.ITetra.volume_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ITetra.volume_toSet

/-- info: 'ComputationalGeometry.ITetra.measurableSet_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ITetra.measurableSet_toSet

/-- info: 'ComputationalGeometry.volume_kuhn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_kuhn

/-- info: 'ComputationalGeometry.volume_unitCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_unitCube

/-- info: 'ComputationalGeometry.kuhn_aedisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.kuhn_aedisjoint

/-- info: 'ComputationalGeometry.Camera.quaternion_re_mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quaternion_re_mul_comm

/-- info: 'ComputationalGeometry.Camera.quaternion_conj_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quaternion_conj_normSq

/-- info: 'ComputationalGeometry.Camera.quaternion_conj_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quaternion_conj_re

/-- info: 'ComputationalGeometry.Camera.image_of_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.image_of_depth_zero

/-- info: 'ComputationalGeometry.Camera.image_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.image_neg

/-- info: 'ComputationalGeometry.Camera.project?_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.project?_eq_none_iff

/-- info: 'ComputationalGeometry.Camera.project?_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.project?_eq_some_iff

/-- info: 'ComputationalGeometry.Camera.image_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.image_two

/-- info: 'ComputationalGeometry.Camera.depth_smul_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.depth_smul_image

/-- info: 'ComputationalGeometry.Camera.transpose_mul_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.transpose_mul_of_orthogonal

/-- info: 'ComputationalGeometry.Camera.world_of_camCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.world_of_camCoords

/-- info: 'ComputationalGeometry.Camera.unproject_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.unproject_project

/-- info: 'ComputationalGeometry.Camera.image_of_pixel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.image_of_pixel

/-- info: 'ComputationalGeometry.Camera.InFrustum.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.InFrustum.smul

/-- info: 'ComputationalGeometry.Camera.InFrustum.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.InFrustum.add

/-- info: 'ComputationalGeometry.Camera.inFrustum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.inFrustum_iff

/-- info: 'ComputationalGeometry.Hull.mem_incTuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.mem_incTuples

/-- info: 'ComputationalGeometry.Hull.InSimplex.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.InSimplex.mem

/-- info: 'ComputationalGeometry.Hull.InHull.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.InHull.mem

/-- info: 'ComputationalGeometry.Hull.mulVec_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.mulVec_gram

/-- info: 'ComputationalGeometry.Hull.gram_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.gram_det_ne_zero

/-- info: 'ComputationalGeometry.Hull.coords_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.coords_eq

/-- info: 'ComputationalGeometry.Hull.InHull.of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.InHull.of_mem

/-- info: 'ComputationalGeometry.Hull.inHull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.inHull_iff

/-- info: 'ComputationalGeometry.Hull.gram_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.gram_map

/-- info: 'ComputationalGeometry.Hull.coords_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.coords_map

/-- info: 'ComputationalGeometry.Hull.inSimplex_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.inSimplex_map_iff

/-- info: 'ComputationalGeometry.Hull.inHull_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.inHull_map_iff

/-- info: 'ComputationalGeometry.Hull.inHull_rat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Hull.inHull_rat_iff

/-- info: 'ComputationalGeometry.range_diffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.range_diffs

/-- info: 'ComputationalGeometry.hulls_meet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hulls_meet_iff

/-- info: 'ComputationalGeometry.mem_convexHull_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexHull_vec

/-- info: 'ComputationalGeometry.inter_nonempty_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inter_nonempty_vec

/-- info: 'ComputationalGeometry.convexHull_inter_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHull_inter_vec

/-- info: 'ComputationalGeometry.cast_qvec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.cast_qvec

/-- info: 'ComputationalGeometry.image_triple_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.image_triple_vec

/-- info: 'ComputationalGeometry.image_pair_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.image_pair_vec

/-- info: 'ComputationalGeometry.range_cast_diffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.range_cast_diffs

/-- info: 'ComputationalGeometry.inHull_diffs_rat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inHull_diffs_rat_iff

/-- info: 'ComputationalGeometry.triTriQ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.triTriQ_iff

/-- info: 'ComputationalGeometry.rayReach_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rayReach_nonneg

/-- info: 'ComputationalGeometry.inner_le_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inner_le_of_mem

/-- info: 'ComputationalGeometry.rayHits_iff_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rayHits_iff_segment

/-- info: 'ComputationalGeometry.rayHits_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rayHits_zero_iff

/-- info: 'ComputationalGeometry.hitSet_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hitSet_convex

/-- info: 'ComputationalGeometry.hitSet_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hitSet_isClosed

/-- info: 'ComputationalGeometry.hitSet_subset_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.hitSet_subset_Icc

/-- info: 'ComputationalGeometry.exists_first_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_first_hit

/-- info: 'ComputationalGeometry.inner_eq_qvec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.inner_eq_qvec

/-- info: 'ComputationalGeometry.rayReachQ_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rayReachQ_cast

/-- info: 'ComputationalGeometry.rayTriQ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.rayTriQ_iff

/-- info: 'ComputationalGeometry.Camera.quatRot_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_mulVec

/-- info: 'ComputationalGeometry.Camera.re_conj_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.re_conj_pure

/-- info: 'ComputationalGeometry.Camera.quatRot_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_mul

/-- info: 'ComputationalGeometry.Camera.quatRot_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_one

/-- info: 'ComputationalGeometry.Camera.quatRot_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_star

/-- info: 'ComputationalGeometry.Camera.quatRot_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_neg

/-- info: 'ComputationalGeometry.Camera.quatRot_transpose_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_transpose_mul

/-- info: 'ComputationalGeometry.Camera.quatRot_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_mul_transpose

/-- info: 'ComputationalGeometry.Camera.det_quatRot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.det_quatRot

/-- info: 'ComputationalGeometry.Camera.quatRot_mem_SO3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_mem_SO3

/-- info: 'ComputationalGeometry.Camera.quatRot_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_eq_one_iff

/-- info: 'ComputationalGeometry.Camera.quatRot_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Camera.quatRot_eq_iff

/-- info: 'ComputationalGeometry.exists_hull_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_hull_chain

/-- info: 'ComputationalGeometry.StrictlyConvexSeq.left_of_consecutive_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.StrictlyConvexSeq.left_of_consecutive_edge

/-- info: 'ComputationalGeometry.StrictlyConvexSeq.left_of_closing_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ComputationalGeometry.StrictlyConvexSeq.left_of_closing_edge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.hullChain_internal_edge_supports_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.hullChain_internal_edge_supports_configuration

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.generalPosition_hullSideLengthSum_abs_sub_le_of_pointwise_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.generalPosition_hullSideLengthSum_abs_sub_le_of_pointwise_close

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_strictlyConvexRawPolygon_of_hullChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_strictlyConvexRawPolygon_of_hullChain

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.singleIncidentEdge_is_hullSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.singleIncidentEdge_is_hullSide

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.hullChain_closing_edge_supports_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.hullChain_closing_edge_supports_configuration

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edge_mem_of_supporting_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edge_mem_of_supporting_midpoint

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.realization_subset_halfplane_of_vertex_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.realization_subset_halfplane_of_vertex_support

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.hullChain_edges_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.hullChain_edges_mem

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.hullChain_side_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.hullChain_side_injective

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_eq_hullChain_sideLengthSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_eq_hullChain_sideLengthSum

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_le_two_pi_mul_radius_of_hull_in_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_le_two_pi_mul_radius_of_hull_in_disk

/-- info: 'ComputationalGeometry.Heilbronn.abs_cross_le_hexn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.abs_cross_le_hexn

/-- info: 'ComputationalGeometry.Heilbronn.hexn_perimeter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.hexn_perimeter_le

/-- info: 'ComputationalGeometry.Heilbronn.square_le_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_le_hull

/-- info: 'ComputationalGeometry.Heilbronn.triangle_le_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_le_hull

/-- info: 'ComputationalGeometry.Heilbronn.square_upperBound_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upperBound_hull

/-- info: 'ComputationalGeometry.Heilbronn.triangle_upperBound_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_upperBound_hull

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_10

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_36

/-- info: 'ComputationalGeometry.Heilbronn.triangle_upper_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.triangle_upper_9

/-- info: 'ComputationalGeometry.IsSpread.mono_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSpread.mono_set

/-- info: 'ComputationalGeometry.IsSpread.comp_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSpread.comp_embedding

/-- info: 'ComputationalGeometry.isSpread_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isSpread_comp_perm

/-- info: 'ComputationalGeometry.IsSpread.of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSpread.of_succ

/-- info: 'ComputationalGeometry.IsSpread.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSpread.map

/-- info: 'ComputationalGeometry.exists_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_optimal

/-- info: 'ComputationalGeometry.isSpread3_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isSpread3_iff

/-- info: 'ComputationalGeometry.isSep_iff_isSpread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isSep_iff_isSpread

/-- info: 'ComputationalGeometry.IsSep.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSep.injective

/-- info: 'ComputationalGeometry.exists_optimal_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_optimal_sep

/-- info: 'ComputationalGeometry.IsSep.le_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSep.le_of_cover

/-- info: 'ComputationalGeometry.IsSep.eventually_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSep.eventually_le

/-- info: 'ComputationalGeometry.IsSep.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSep.snoc

/-- info: 'ComputationalGeometry.IsSep.cover_of_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSep.cover_of_maximal

/-- info: 'ComputationalGeometry.exists_cover_of_not_isSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_cover_of_not_isSep

/-- info: 'ComputationalGeometry.IsSep.isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSep.isometry

/-- info: 'ComputationalGeometry.IsSep.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsSep.smul

/-- info: 'ComputationalGeometry.isBallPacking_of_isSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isBallPacking_of_isSep

/-- info: 'ComputationalGeometry.disjoint_ball_ball_iff_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.disjoint_ball_ball_iff_of_nonneg

/-- info: 'ComputationalGeometry.mem_erodedRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_erodedRegion

/-- info: 'ComputationalGeometry.erodedRegion_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.erodedRegion_mono

/-- info: 'ComputationalGeometry.erodedRegion_antitone_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.erodedRegion_antitone_radius

/-- info: 'ComputationalGeometry.erodedRegion_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.erodedRegion_subset

/-- info: 'ComputationalGeometry.IsBallPacking.centers_in_erodedRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.centers_in_erodedRegion

/-- info: 'ComputationalGeometry.isBallPacking_iff_isSep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isBallPacking_iff_isSep

/-- info: 'ComputationalGeometry.IsBallPacking.mono_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.mono_set

/-- info: 'ComputationalGeometry.IsBallPacking.comp_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.comp_embedding

/-- info: 'ComputationalGeometry.IsBallPacking.comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.comp_perm

/-- info: 'ComputationalGeometry.IsBallPacking.mono_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.mono_radius

/-- info: 'ComputationalGeometry.IsBallPacking.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.injective

/-- info: 'ComputationalGeometry.erodedRegion_isometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.erodedRegion_isometryEquiv

/-- info: 'ComputationalGeometry.erodedRegion_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.erodedRegion_smul

/-- info: 'ComputationalGeometry.IsBallPacking.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.smul

/-- info: 'ComputationalGeometry.IsBallPacking.isometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.isometryEquiv

/-- info: 'ComputationalGeometry.erodedRegion_eq_iInter_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.erodedRegion_eq_iInter_add

/-- info: 'ComputationalGeometry.isClosed_erodedRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isClosed_erodedRegion

/-- info: 'ComputationalGeometry.isCompact_erodedRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isCompact_erodedRegion

/-- info: 'ComputationalGeometry.maxSeparation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxSeparation_spec

/-- info: 'ComputationalGeometry.maxSeparation_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxSeparation_nonneg

/-- info: 'ComputationalGeometry.maxSeparation_pos_of_exists_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxSeparation_pos_of_exists_injective

/-- info: 'ComputationalGeometry.maxSeparation_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxSeparation_smul

/-- info: 'ComputationalGeometry.exists_isSep_smul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_isSep_smul_iff

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_iff_unitDiskMaxSeparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_iff_unitDiskMaxSeparation

/-- info: 'ComputationalGeometry.exists_injective_points_unitDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_injective_points_unitDisk

/-- info: 'ComputationalGeometry.unitDiskMaxSeparation_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskMaxSeparation_pos

/-- info: 'ComputationalGeometry.one_lt_radius_of_circleInCirclePacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.one_lt_radius_of_circleInCirclePacking

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_iff_unitDiskOptimalRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_iff_unitDiskOptimalRadius

/-- info: 'ComputationalGeometry.unitDiskContainerScale_eq_circleInCircleOptimalRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskContainerScale_eq_circleInCircleOptimalRadius

/-- info: 'ComputationalGeometry.unitDiskMaxPackingRadius_eq_maxSeparation_div_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskMaxPackingRadius_eq_maxSeparation_div_add_two

/-- info: 'ComputationalGeometry.volume_planarBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_planarBall

/-- info: 'ComputationalGeometry.volume_planarClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_planarClosedBall

/-- info: 'ComputationalGeometry.volume_planarSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.volume_planarSphere

/-- info: 'ComputationalGeometry.sum_volume_planarBall_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_volume_planarBall_le

/-- info: 'ComputationalGeometry.IsBallPacking.area_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsBallPacking.area_bound

/-- info: 'ComputationalGeometry.convexHull_volume_le_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHull_volume_le_disk

/-- info: 'ComputationalGeometry.circleInCircle_area_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_area_bound

/-- info: 'ComputationalGeometry.sqrt_card_le_of_circleInCirclePacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sqrt_card_le_of_circleInCirclePacking

/-- info: 'ComputationalGeometry.sum_ordered_dist_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_ordered_dist_sq

/-- info: 'ComputationalGeometry.sum_pairwise_dist_sq_eq_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_pairwise_dist_sq_eq_second_moment

/-- info: 'ComputationalGeometry.moment_separation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.moment_separation_bound

/-- info: 'ComputationalGeometry.moment_lower_bound_of_circleInCirclePacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.moment_lower_bound_of_circleInCirclePacking

/-- info: 'ComputationalGeometry.checkCirclePacking_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.checkCirclePacking_sound

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_two_iff

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_three_iff

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_one_iff

/-- info: 'ComputationalGeometry.Point2D.norm_toComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Point2D.norm_toComplex

/-- info: 'ComputationalGeometry.Point2D.exists_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Point2D.exists_polar

/-- info: 'ComputationalGeometry.Point2D.toComplex_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Point2D.toComplex_ne_zero

/-- info: 'ComputationalGeometry.Point2D.arg_div_coe_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Point2D.arg_div_coe_angle

/-- info: 'ComputationalGeometry.Point2D.inner_toComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Point2D.inner_toComplex

/-- info: 'ComputationalGeometry.Point2D.angle_eq_abs_arg_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Point2D.angle_eq_abs_arg_div

/-- info: 'ComputationalGeometry.dist_eq_two_mul_radius_sin_half_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dist_eq_two_mul_radius_sin_half_angle

/-- info: 'ComputationalGeometry.norm_sub_le_radial_angle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.norm_sub_le_radial_angle_bound

/-- info: 'ComputationalGeometry.normalizedArgument_coe_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.normalizedArgument_coe_angle

/-- info: 'ComputationalGeometry.angularArguments_endpoint_indices_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.angularArguments_endpoint_indices_ne

/-- info: 'ComputationalGeometry.exists_distinctIndices_of_wraparoundAngularGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_distinctIndices_of_wraparoundAngularGap

/-- info: 'ComputationalGeometry.exists_distinctIndices_of_angularGap_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_distinctIndices_of_angularGap_mem

/-- info: 'ComputationalGeometry.exists_distinctIndices_angularGap_le_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_distinctIndices_angularGap_le_average

/-- info: 'ComputationalGeometry.exists_distinctIndices_angle_le_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_distinctIndices_angle_le_average

/-- info: 'ComputationalGeometry.Point2D.angle_le_of_normalizedArgument_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Point2D.angle_le_of_normalizedArgument_gap

/-- info: 'ComputationalGeometry.exists_pair_dist_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_pair_dist_le_of_ball

/-- info: 'ComputationalGeometry.unitDiskMaxSeparation_le_angularBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskMaxSeparation_le_angularBound

/-- info: 'ComputationalGeometry.angular_lower_bound_of_circleInCirclePacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.angular_lower_bound_of_circleInCirclePacking

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_angular_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_angular_lower_bound

/-- info: 'ComputationalGeometry.one_le_two_sin_pi_div_n' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.one_le_two_sin_pi_div_n

/-- info: 'ComputationalGeometry.two_sin_pi_div_n_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.two_sin_pi_div_n_le_one

/-- info: 'ComputationalGeometry.circleInCircle_chord_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_chord_lower_bound

/-- info: 'ComputationalGeometry.circleInCircle_three_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_three_lower_bound

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_four_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_four_iff

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_five_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_five_iff

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_six_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_six_iff

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_seven_iff

/-- info: 'ComputationalGeometry.smallCirclePackingOptimalRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.smallCirclePackingOptimalRadius

/-- info: 'ComputationalGeometry.exists_circleInCirclePacking_iff_smallCirclePackingOptimalRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_circleInCirclePacking_iff_smallCirclePackingOptimalRadius

/-- info: 'ComputationalGeometry.maxPackingRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxPackingRadius

/-- info: 'ComputationalGeometry.maxPackingRadius_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxPackingRadius_spec

/-- info: 'ComputationalGeometry.maxPackingRadius_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxPackingRadius_antitone

/-- info: 'ComputationalGeometry.exists_unitPacking_smul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_unitPacking_smul_iff

/-- info: 'ComputationalGeometry.exists_minimal_unitContainerScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_minimal_unitContainerScale

/-- info: 'ComputationalGeometry.closedBall_subset_originClosedBall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.closedBall_subset_originClosedBall_iff

/-- info: 'ComputationalGeometry.closedBall_subset_originClosedBall_iff_of_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.closedBall_subset_originClosedBall_iff_of_nontrivial

/-- info: 'ComputationalGeometry.IsCircleInCirclePacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.IsCircleInCirclePacking

/-- info: 'ComputationalGeometry.isBallPacking_iff_isCircleInCirclePacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isBallPacking_iff_isCircleInCirclePacking

/-- info: 'ComputationalGeometry.one_le_radius_of_isCircleInCirclePacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.one_le_radius_of_isCircleInCirclePacking

/-- info: 'ComputationalGeometry.packingClearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.packingClearance

/-- info: 'ComputationalGeometry.continuous_packingClearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.continuous_packingClearance

/-- info: 'ComputationalGeometry.isBallPacking_iff_le_packingClearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isBallPacking_iff_le_packingClearance

/-- info: 'ComputationalGeometry.exists_optimal_ballPacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_optimal_ballPacking

/-- info: 'ComputationalGeometry.feasiblePackingData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.feasiblePackingData

/-- info: 'ComputationalGeometry.isClosed_feasiblePackingData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isClosed_feasiblePackingData

/-- info: 'ComputationalGeometry.isCompact_feasiblePackingData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isCompact_feasiblePackingData

/-- info: 'ComputationalGeometry.exists_ballPacking_fin_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_ballPacking_fin_zero

/-- info: 'ComputationalGeometry.no_optimal_ballPacking_fin_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.no_optimal_ballPacking_fin_zero

/-- info: 'ComputationalGeometry.oneBallClearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oneBallClearance

/-- info: 'ComputationalGeometry.continuous_oneBallClearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.continuous_oneBallClearance

/-- info: 'ComputationalGeometry.isBallPacking_fin_one_iff_le_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isBallPacking_fin_one_iff_le_clearance

/-- info: 'ComputationalGeometry.exists_optimal_ballPacking_fin_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_optimal_ballPacking_fin_one

/-- info: 'ComputationalGeometry.maxSeparation_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxSeparation_antitone

/-- info: 'ComputationalGeometry.maxSeparation_mono_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxSeparation_mono_set

/-- info: 'ComputationalGeometry.maxSeparation_isometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.maxSeparation_isometryEquiv

/-- info: 'ComputationalGeometry.Interval.Ival.add_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.Ival.add_mem

/-- info: 'ComputationalGeometry.Interval.Ival.neg_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.Ival.neg_mem

/-- info: 'ComputationalGeometry.Interval.Ival.sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.Ival.sub_mem

/-- info: 'ComputationalGeometry.Interval.Ival.mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.Ival.mul_mem

/-- info: 'ComputationalGeometry.Interval.Ival.sq_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.Ival.sq_mem

/-- info: 'ComputationalGeometry.Interval.Ival.mul_sub'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.Ival.mul_sub'

/-- info: 'ComputationalGeometry.Interval.Ival.sq_sub'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.Ival.sq_sub'

/-- info: 'ComputationalGeometry.Interval.IExpr.ieval_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.IExpr.ieval_mem

/-- info: 'ComputationalGeometry.Interval.IExpr.ieval_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.IExpr.ieval_mono

/-- info: 'ComputationalGeometry.Interval.IExpr.dependency_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.IExpr.dependency_example

/-- info: 'ComputationalGeometry.Interval.inBox_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.inBox_split

/-- info: 'ComputationalGeometry.Interval.provePos_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.provePos_sound

/-- info: 'ComputationalGeometry.Interval.proveNonneg_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.proveNonneg_sound

/-- info: 'ComputationalGeometry.Interval.provePos_false_of_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.provePos_false_of_point

/-- info: 'ComputationalGeometry.Interval.lowerBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.lowerBound_le

/-- info: 'ComputationalGeometry.Interval.exists_le_upperAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.exists_le_upperAt

/-- info: 'ComputationalGeometry.Interval.min_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Interval.min_bracket

/-- info: 'ComputationalGeometry.covers_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.covers_of_pieces

/-- info: 'ComputationalGeometry.exact_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exact_of_cells

/-- info: 'ComputationalGeometry.not_coversSq_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_coversSq_of_far

/-- info: 'ComputationalGeometry.orient_bisectQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_bisectQ

/-- info: 'ComputationalGeometry.mem_halfPlane_bisectQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_halfPlane_bisectQ

/-- info: 'ComputationalGeometry.convexHull_cellPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convexHull_cellPiece

/-- info: 'ComputationalGeometry.covers_coverRadSqQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.covers_coverRadSqQ

/-- info: 'ComputationalGeometry.exists_far_coverRadSqQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_far_coverRadSqQ

/-- info: 'ComputationalGeometry.not_covers_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.not_covers_of_lt

/-- info: 'ComputationalGeometry.coverRadius_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.coverRadius_eq

/-- info: 'ComputationalGeometry.norm_regularPolygonPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.norm_regularPolygonPoint

/-- info: 'ComputationalGeometry.dist_regularPolygonPoint_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.dist_regularPolygonPoint_lower

/-- info: 'ComputationalGeometry.regularPolygon_minimum_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.regularPolygon_minimum_distance

/-- info: 'ComputationalGeometry.unitDiskMaxPackingRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskMaxPackingRadius

/-- info: 'ComputationalGeometry.unitDiskMaxPackingRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskMaxPackingRadius_pos

/-- info: 'ComputationalGeometry.unitDiskContainerScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskContainerScale

/-- info: 'ComputationalGeometry.exists_unitDiskPacking_iff_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_unitDiskPacking_iff_scale

/-- info: 'ComputationalGeometry.unitDiskContainerScale_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.unitDiskContainerScale_mono

/-- info: 'ComputationalGeometry.exists_unitDiskPacking_one_iff_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_unitDiskPacking_one_iff_scale

/-- info: 'LeapsInBoundsCompat.isPacking_iff_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.isPacking_iff_internal

/-- info: 'LeapsInBoundsCompat.radicalLowerBound_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalLowerBound_four

/-- info: 'LeapsInBoundsCompat.radicalLowerBound_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalLowerBound_six

/-- info: 'LeapsInBoundsCompat.radicalLowerBound_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalLowerBound_seven

/-- info: 'LeapsInBoundsCompat.radicalUpperBound_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalUpperBound_four

/-- info: 'LeapsInBoundsCompat.radicalUpperBound_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalUpperBound_six

/-- info: 'LeapsInBoundsCompat.radicalUpperBound_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalUpperBound_seven

/-- info: 'ComputationalGeometry.sum_unordered_dist_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_unordered_dist_sq

/-- info: 'ComputationalGeometry.oler_triangle_inequality_of_heron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_triangle_inequality_of_heron

/-- info: 'ComputationalGeometry.heron_identity_of_orient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.heron_identity_of_orient

/-- info: 'ComputationalGeometry.oler_triangle_inequality_of_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_triangle_inequality_of_points

/-- info: 'ComputationalGeometry.oler_quadrilateral_inequality_of_area_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_quadrilateral_inequality_of_area_lower_bound

/-- info: 'ComputationalGeometry.sin_pi_div_three_le_of_mem_middle_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sin_pi_div_three_le_of_mem_middle_third

/-- info: 'ComputationalGeometry.sin_pi_div_three_le_of_two_angles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sin_pi_div_three_le_of_two_angles

/-- info: 'ComputationalGeometry.oler_choose_angle_pair_of_two_triangle_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_choose_angle_pair_of_two_triangle_sums

/-- info: 'ComputationalGeometry.orient_sum_eq_of_quadrilateral_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_sum_eq_of_quadrilateral_diagonal

/-- info: 'ComputationalGeometry.abs_cross_eq_sin_angle_mul_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.abs_cross_eq_sin_angle_mul_norms

/-- info: 'ComputationalGeometry.abs_orient_eq_dist_mul_sin_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.abs_orient_eq_dist_mul_sin_angle

/-- info: 'ComputationalGeometry.sine_area_eq_orient_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sine_area_eq_orient_of_nonneg

/-- info: 'ComputationalGeometry.oler_quadrilateral_sine_area_eq_orient_of_ccw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_quadrilateral_sine_area_eq_orient_of_ccw

/-- info: 'ComputationalGeometry.oler_quadrilateral_sine_area_diagonal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_quadrilateral_sine_area_diagonal_eq

/-- info: 'ComputationalGeometry.oler_quadrilateral_inequality_of_diagonal_data_of_ccw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_quadrilateral_inequality_of_diagonal_data_of_ccw

/-- info: 'ComputationalGeometry.oler_disk_radius_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_disk_radius_lower_bound

/-- info: 'ComputationalGeometry.oler_unit_disk_container_radius_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_unit_disk_container_radius_lower_bound

/-- info: 'ComputationalGeometry.oler_disk_radius_gt_of_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_disk_radius_gt_of_threshold

/-- info: 'ComputationalGeometry.oler_unit_disk_container_radius_gt_of_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_unit_disk_container_radius_gt_of_threshold

/-- info: 'ComputationalGeometry.oler_disk_coefficients_rational_upper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_disk_coefficients_rational_upper_bounds

/-- info: 'ComputationalGeometry.oler_rational_center_threshold_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_rational_center_threshold_lt

/-- info: 'ComputationalGeometry.oler_disk_radius_gt_rational_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_disk_radius_gt_rational_threshold

/-- info: 'ComputationalGeometry.oler_unit_disk_container_radius_gt_rational_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_unit_disk_container_radius_gt_rational_threshold

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.quadrilateral_diagonal_orientations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.quadrilateral_diagonal_orientations

/-- info: 'ComputationalGeometry.olerQuadrilateralRing_two_fan_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.olerQuadrilateralRing_two_fan_regions

/-- info: 'ComputationalGeometry.olerQuadrilateralRing_noThreeCollinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.olerQuadrilateralRing_noThreeCollinear

/-- info: 'ComputationalGeometry.simplexHull_twoTriangles_eq_of_strictlyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.simplexHull_twoTriangles_eq_of_strictlyConvex

/-- info: 'ComputationalGeometry.otherDiagonal_not_edge_of_strictlyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.otherDiagonal_not_edge_of_strictlyConvex

/-- info: 'ComputationalGeometry.olerQuadrilateralRing_diagonals_properlyIntersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.olerQuadrilateralRing_diagonals_properlyIntersect

/-- info: 'ComputationalGeometry.olerQuadrilateralRing_strictlyConvex_of_projection_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.olerQuadrilateralRing_strictlyConvex_of_projection_bounds

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_strictlyConvex_incidentQuadrilateral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_strictlyConvex_incidentQuadrilateral

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.quadrilateral_angle_pair_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.quadrilateral_angle_pair_choice

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.quadrilateral_opposite_angle_sum_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.quadrilateral_opposite_angle_sum_choice

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.oler_local_estimate_of_selected_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.oler_local_estimate_of_selected_diagonal

/-- info: 'ComputationalGeometry.RawPolygon.StrictlyConvex.oler_local_estimate_of_both_diagonals_longest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.StrictlyConvex.oler_local_estimate_of_both_diagonals_longest

/-- info: 'ComputationalGeometry.Examples.Packing.thinOlerRing_strictlyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Examples.Packing.thinOlerRing_strictlyConvex

/-- info: 'ComputationalGeometry.pi_div_three_le_angle_of_longest_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.pi_div_three_le_angle_of_longest_side

/-- info: 'ComputationalGeometry.oler_quadrilateral_inequality_of_angle_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_quadrilateral_inequality_of_angle_data

/-- info: 'ComputationalGeometry.oler_quadrilateral_inequality_of_diagonal_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_quadrilateral_inequality_of_diagonal_data

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edge_face_of_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edge_face_of_triangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_card_le_two

/-- info: 'ComputationalGeometry.finite_planarSimplicialComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.finite_planarSimplicialComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edgeLength_eq_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edgeLength_eq_dist

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edgeLength_pair_eq_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edgeLength_pair_eq_dist

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_min_edgeLengthSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_min_edgeLengthSum

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edgeLength_le_of_minimal_edgeFlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edgeLength_le_of_minimal_edgeFlip

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edgeLength_le_of_edgeLengthSum_le_edgeFlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edgeLength_le_of_edgeLengthSum_le_edgeFlip

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.deleteIsolatedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.deleteIsolatedEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.deleteBoundaryTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.deleteBoundaryTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_deleteIsolatedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_deleteIsolatedEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_eq_of_add_edge_add_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_eq_of_add_edge_add_triangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_deleteBoundaryTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_deleteBoundaryTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.faces_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.faces_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.area_deleteIsolatedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.area_deleteIsolatedEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.area_deleteBoundaryTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.area_deleteBoundaryTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.area_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.area_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeterMultiplicity_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeterMultiplicity_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_deleteBoundaryTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_deleteBoundaryTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeterMultiplicity_deleteBoundaryTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeterMultiplicity_deleteBoundaryTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_deleteBoundaryTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_deleteBoundaryTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeterCorrection_eq_outerSideLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeterCorrection_eq_outerSideLengths

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeterCorrection_eq_outerSideLengths_of_vertex_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeterCorrection_eq_outerSideLengths_of_vertex_data

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeterCorrection_twoTriangles_eq_outerSides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeterCorrection_twoTriangles_eq_outerSides

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.simplexHull_volume_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.simplexHull_volume_ne_top

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.area_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.area_ne_top

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.volume_simplexHull_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.volume_simplexHull_triple

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.simplexHull_triple_eq_triangle_toSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.simplexHull_triple_eq_triangle_toSet

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_eq_of_affineIndependent_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_eq_of_affineIndependent_union

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteBoundaryTriangle_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteBoundaryTriangle_of_local

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteInteriorEdgePair_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteInteriorEdgePair_of_local

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.boundaryTriangle_localEstimate_of_longestEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.boundaryTriangle_localEstimate_of_longestEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteBoundaryTriangle_of_longestEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteBoundaryTriangle_of_longestEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_longest_edge_incidence_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_longest_edge_incidence_cases

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.not_subset_face_of_not_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.not_subset_face_of_not_edge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteLongestEdge_of_zero_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteLongestEdge_of_zero_incidence

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.twoIncidentTriangles_localEstimate_of_flipLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.twoIncidentTriangles_localEstimate_of_flipLength

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteLongestEdge_of_two_incident_of_flipLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteLongestEdge_of_two_incident_of_flipLength

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.twoIncidentTriangles_localEstimate_of_minimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.twoIncidentTriangles_localEstimate_of_minimality

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteLongestEdge_of_two_incident_of_minimality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteLongestEdge_of_two_incident_of_minimality

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_global_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_global_bound

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.not_subset_face_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.not_subset_face_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_flipQuadrilateral_in_at_most_two_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_flipQuadrilateral_in_at_most_two_vertices

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_deleteIsolatedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_deleteIsolatedEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteIsolatedEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.olerFunctional_deleteIsolatedEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_longest_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_longest_edge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_face_vertices_of_incidentTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_face_vertices_of_incidentTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_two_incident_face_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_two_incident_face_vertices

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.triangle_outer_sides_le_of_longest_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.triangle_outer_sides_le_of_longest_edge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.two_incident_third_vertices_project_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.two_incident_third_vertices_project_between

/-- info: 'ComputationalGeometry.card_le_two_of_pairwise_negative_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_le_two_of_pairwise_negative_products

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edge_subset_face_of_mem_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edge_subset_face_of_mem_segment

/-- info: 'ComputationalGeometry.card_inter_four_le_two_of_not_opposite_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_inter_four_le_two_of_not_opposite_pairs

/-- info: 'ComputationalGeometry.circleInCircle_natSqrt_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_natSqrt_lower_bound

/-- info: 'ComputationalGeometry.circleInCircle_integer_lower_bound_of_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_integer_lower_bound_of_sq_le

/-- info: 'ComputationalGeometry.circleInCircle_rational_lower_bound_of_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_rational_lower_bound_of_sq_le

/-- info: 'ComputationalGeometry.circleInCircle_milli_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_milli_lower_bound

/-- info: 'ComputationalGeometry.circleInCircle_lower_bounds_22_to_36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circleInCircle_lower_bounds_22_to_36

/-- info: 'ComputationalGeometry.moment_separation_bound_eq_of_boundary_centroid_equidistant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.moment_separation_bound_eq_of_boundary_centroid_equidistant

/-- info: 'ComputationalGeometry.regularPolygon_minimum_distance_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.regularPolygon_minimum_distance_isometry

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.existsUnique_thirdVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.existsUnique_thirdVertex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.orient_ne_zero_of_triangle_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.orient_ne_zero_of_triangle_face

/-- info: 'ComputationalGeometry.disjoint_triangle_interiors_of_inter_eq_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.disjoint_triangle_interiors_of_inter_eq_edge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.disjoint_triangle_interiors_of_edge_face_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.disjoint_triangle_interiors_of_edge_face_pair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.orient_lt_zero_of_shared_edge_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.orient_lt_zero_of_shared_edge_faces

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.orient_mul_neg_of_shared_edge_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.orient_mul_neg_of_shared_edge_faces

/-- info: 'ComputationalGeometry.orient_mul_map_sub_eq_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.orient_mul_map_sub_eq_of_map_eq

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.simplexHull_subset_edge_inter_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.simplexHull_subset_edge_inter_triangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_triangle_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_triangle_of_subset

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.newFlipTriangle_outerSide_intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.newFlipTriangle_outerSide_intersections

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_firstFlipTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_firstFlipTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_secondFlipTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_secondFlipTriangle

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_newFlipDiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.retainedFace_intersects_newFlipDiagonal

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.outerEdges_mem_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.outerEdges_mem_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.outerVertices_mem_deleteInteriorEdgePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.outerVertices_mem_deleteInteriorEdgePair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_subfaces_of_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_subfaces_of_affineIndependent

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.ofTriangleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.ofTriangleFamily

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.triangles_ofTriangleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.triangles_ofTriangleFamily

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.area_ofTriangleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.area_ofTriangleFamily

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_eq_sum_singleIncidentEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_eq_sum_singleIncidentEdges

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_nonempty_ofTriangleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_nonempty_ofTriangleFamily

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_ofTriangleFamily_eq_boundaryEdgeSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_ofTriangleFamily_eq_boundaryEdgeSum

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.card_edges_subset_triangle_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.card_edges_subset_triangle_eq_three

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.sum_incidentTriangle_card_eq_sum_triangle_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.sum_incidentTriangle_card_eq_sum_triangle_edges

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.sum_incidentTriangle_card_eq_three_mul_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.sum_incidentTriangle_card_eq_three_mul_triangles

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.two_mul_edges_card_eq_incidenceSum_add_boundaryCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.two_mul_edges_card_eq_incidenceSum_add_boundaryCard

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.two_mul_edges_card_eq_threeTriangles_add_boundaryCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.two_mul_edges_card_eq_threeTriangles_add_boundaryCard

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_eq_one_of_triangulation_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_eq_one_of_triangulation_counts

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.boundaryEdge_count_eq_of_eulerCharacteristic_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.boundaryEdge_count_eq_of_eulerCharacteristic_eq_one

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_planarComplex_of_generalPositionTriangulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_planarComplex_of_generalPositionTriangulation

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_generalPosition_hullComplex_boundaryData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_generalPosition_hullComplex_boundaryData

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_generalPosition_oler_complex_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_generalPosition_oler_complex_bound

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.generalPosition_oler_bound_by_hull_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.generalPosition_oler_bound_by_hull_sides

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.convexHull_range_subset_cthickening_of_pointwise_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.convexHull_range_subset_cthickening_of_pointwise_close

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.convexHull_range_mutually_in_cthickening_of_pointwise_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.convexHull_range_mutually_in_cthickening_of_pointwise_close

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.generalPosition_oler_bound_in_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.generalPosition_oler_bound_in_disk

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.generalPosition_oler_area_bound_in_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.generalPosition_oler_area_bound_in_disk

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_bound_in_disk_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_bound_in_disk_of_three_le

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_bound_in_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_bound_in_disk

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_bound

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_radius_gt_rational_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_radius_gt_rational_threshold

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.orientationZero_isNowhereDense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.orientationZero_isNowhereDense

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_point_in_ball_off_finite_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_point_in_ball_off_finite_lines

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_close_generalPosition_configuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_close_generalPosition_configuration

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_subfaces_of_flipTriangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.simplexHull_inter_subfaces_of_flipTriangles

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.vertexIndices_eq_biUnion_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.vertexIndices_eq_biUnion_vertices

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.vertexIndices_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.vertexIndices_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.realization_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.realization_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.card_two_subset_triple_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.card_two_subset_triple_eq_pair

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edges_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edges_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.triangles_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.triangles_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.card_triangles_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.card_triangles_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.card_edges_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.card_edges_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.eulerCharacteristic_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.flipTriangleAreas_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.flipTriangleAreas_eq

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.area_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.area_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.perimeter_flipInteriorEdgePairComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.perimeter_flipInteriorEdgePairComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.flipDiagonal_length_ge_of_minimalComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.flipDiagonal_length_ge_of_minimalComplex

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.flipDiagonal_length_ge_of_minimalComplex_with_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.flipDiagonal_length_ge_of_minimalComplex_with_invariants

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_min_edgeLengthSum_with_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_min_edgeLengthSum_with_invariants

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.segment_mem_line_eq_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.segment_mem_line_eq_endpoint

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.newFlipTriangles_inter_eq_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.newFlipTriangles_inter_eq_diagonal

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.affineIndependent_finset_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.affineIndependent_finset_triple

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.affineIndependent_finset_triple_of_orient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.affineIndependent_finset_triple_of_orient

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.affineIndependent_finset_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.affineIndependent_finset_subset

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.newFlipTriangles_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.newFlipTriangles_affineIndependent

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.newFlipDiagonal_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.newFlipDiagonal_affineIndependent

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.edge_subset_face_of_mem_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.edge_subset_face_of_mem_segment

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_ball_inside_realization_avoiding_faces_not_containing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_ball_inside_realization_avoiding_faces_not_containing

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_opposite_orientation_points_in_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_opposite_orientation_points_in_ball

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_vertex_positive_side_of_mem_simplexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_vertex_positive_side_of_mem_simplexHull

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_vertex_negative_side_of_mem_simplexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_vertex_negative_side_of_mem_simplexHull

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.exists_incidentTriangles_on_opposite_sides_of_interior_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.exists_incidentTriangles_on_opposite_sides_of_interior_midpoint

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_card_eq_two_of_interior_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_card_eq_two_of_interior_midpoint

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.midpoint_mem_frontier_of_singleIncidentEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.midpoint_mem_frontier_of_singleIncidentEdge

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_card_eq_one_of_supportingEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.incidentTriangles_card_eq_one_of_supportingEdge

/-- info: 'ComputationalGeometry.sum_dirDet_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sum_dirDet_le_four

/-- info: 'ComputationalGeometry.exists_small_ear_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_small_ear_cubic

/-- info: 'ComputationalGeometry.exists_small_triangle_of_convexChain_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_small_triangle_of_convexChain_cubic

/-- info: 'ComputationalGeometry.Heilbronn.square_le_hull_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_le_hull_cubic

/-- info: 'ComputationalGeometry.Heilbronn.square_upperBound_hull_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upperBound_hull_cubic

/-- info: 'ComputationalGeometry.Heilbronn.squareRadicalUpperBound_hull_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.squareRadicalUpperBound_hull_cubic

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_9

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_9

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_10

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_10

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_11

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_11

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_12

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_12

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_13

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_13

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_14

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_14

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_15

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_15

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_16

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_16

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_17

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_17

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_18

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_18

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_19

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_19

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_20

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_20

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_21

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_21

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_22

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_22

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_23

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_23

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_24

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_24

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_25

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_25

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_26

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_26

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_27

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_27

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_28

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_28

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_29

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_29

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_30

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_30

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_31

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_31

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_32

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_32

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_33

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_33

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_34

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_34

/-- info: 'ComputationalGeometry.Heilbronn.square_upper_cubic_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_upper_cubic_35

/-- info: 'ComputationalGeometry.Heilbronn.square_radical_upper_cubic_35' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Heilbronn.square_radical_upper_cubic_35

/-- info: 'ComputationalGeometry.Simplify.scan_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.scan_congr

/-- info: 'ComputationalGeometry.Simplify.mem_kept_iff_lt_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.mem_kept_iff_lt_level

/-- info: 'ComputationalGeometry.Simplify.kept_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.kept_anti

/-- info: 'ComputationalGeometry.Simplify.exists_chord_of_notMem_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.exists_chord_of_notMem_kept

/-- info: 'ComputationalGeometry.Simplify.kept_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.kept_scale

/-- info: 'ComputationalGeometry.Simplify.dist_segment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.dist_segment_le

/-- info: 'ComputationalGeometry.ringSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ringSum_eq

/-- info: 'ComputationalGeometry.ringSum_clipRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ringSum_clipRing

/-- info: 'ComputationalGeometry.edgeContribution_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.edgeContribution_split

/-- info: 'ComputationalGeometry.windingNumber_clipRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.windingNumber_clipRing

/-- info: 'ComputationalGeometry.windingNumber_clipRings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.windingNumber_clipRings

/-- info: 'ComputationalGeometry.windingNumber_clipRings_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.windingNumber_clipRings_perm

/-- info: 'ComputationalGeometry.signedArea2_clipRing_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.signedArea2_clipRing_add

/-- info: 'ComputationalGeometry.signedArea_piece_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.signedArea_piece_gt

/-- info: 'ComputationalGeometry.windingNumber_const_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.windingNumber_const_of_convex

/-- info: 'ComputationalGeometry.lineMap_mem_rect_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.lineMap_mem_rect_iff

/-- info: 'ComputationalGeometry.clip_eq_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.clip_eq_empty_iff

/-- info: 'ComputationalGeometry.exists_pair_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_pair_potential

/-- info: 'ComputationalGeometry.disjoint_of_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.disjoint_of_side

/-- info: 'ComputationalGeometry.exists_path_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_path_potential

/-- info: 'ComputationalGeometry.ringSum_flatMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ringSum_flatMap

/-- info: 'ComputationalGeometry.Chains.totalWinding_rings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Chains.totalWinding_rings

/-- info: 'ComputationalGeometry.Chains.exists_turns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Chains.exists_turns

/-- info: 'ComputationalGeometry.eq_of_eq_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.eq_of_eq_at

/-- info: 'ComputationalGeometry.eq_of_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.eq_of_zero_one

/-- info: 'ComputationalGeometry.ringSum_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ringSum_join

/-- info: 'ComputationalGeometry.ringSum_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.ringSum_reverse

/-- info: 'ComputationalGeometry.signedArea2_of_winding_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.signedArea2_of_winding_rect

/-- info: 'ComputationalGeometry.totalArea2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.totalArea2_eq

/-- info: 'ComputationalGeometry.turns_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.turns_eq_zero

/-- info: 'ComputationalGeometry.RawPolygon.momentX_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.momentX_eq_integral

/-- info: 'ComputationalGeometry.RawPolygon.momentY_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.momentY_eq_integral

/-- info: 'ComputationalGeometry.RawPolygon.centreOfMass_x_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.centreOfMass_x_mul

/-- info: 'ComputationalGeometry.RawPolygon.centreOfMass_y_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.centreOfMass_y_mul

/-- info: 'ComputationalGeometry.RawPolygon.centreOfMass_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.centreOfMass_translate

/-- info: 'ComputationalGeometry.RawPolygon.centreOfMass_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.centreOfMass_triangle

/-- info: 'ComputationalGeometry.buffer_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.buffer_iUnion

/-- info: 'ComputationalGeometry.buffer_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.buffer_buffer

/-- info: 'ComputationalGeometry.isClosed_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.isClosed_buffer

/-- info: 'ComputationalGeometry.convex_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.convex_buffer

/-- info: 'ComputationalGeometry.mem_buffer_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_buffer_segment

/-- info: 'ComputationalGeometry.buffer_eq_union_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.buffer_eq_union_frontier

/-- info: 'ComputationalGeometry.RawPolygon.mem_buffer_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.mem_buffer_region

/-- info: 'ComputationalGeometry.PolygonWithHoles.mem_buffer_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.mem_buffer_region

/-- info: 'ComputationalGeometry.mem_convexHull_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_convexHull_sector

/-- info: 'ComputationalGeometry.buffer_subset_polyBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.buffer_subset_polyBuffer

/-- info: 'ComputationalGeometry.polyBuffer_subset_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.polyBuffer_subset_buffer

/-- info: 'ComputationalGeometry.midpoint_not_mem_roundPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.midpoint_not_mem_roundPolygon

/-- info: 'ComputationalGeometry.arc_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.arc_error_le

/-- info: 'ComputationalGeometry.arc_error_le_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.arc_error_le_of_steps

/-- info: 'ComputationalGeometry.arc_piece_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.arc_piece_lt

/-- info: 'ComputationalGeometry.corner_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.corner_error_le

/-- info: 'ComputationalGeometry.RegionExpr.frontier_toSet_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RegionExpr.frontier_toSet_subset

/-- info: 'ComputationalGeometry.RegionExpr.subset_or_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RegionExpr.subset_or_disjoint

/-- info: 'ComputationalGeometry.RegionExpr.subset_iff_memI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RegionExpr.subset_iff_memI

/-- info: 'ComputationalGeometry.mem_frontier_inter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_frontier_inter_iff

/-- info: 'ComputationalGeometry.mem_frontier_union_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_frontier_union_iff

/-- info: 'ComputationalGeometry.mem_frontier_sdiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.mem_frontier_sdiff_iff

/-- info: 'ComputationalGeometry.frontier_piece_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.frontier_piece_inter

/-- info: 'ComputationalGeometry.frontier_piece_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.frontier_piece_union

/-- info: 'ComputationalGeometry.frontier_piece_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.frontier_piece_sdiff

/-- info: 'ComputationalGeometry.halfPlanes_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.halfPlanes_same

/-- info: 'ComputationalGeometry.halfPlanes_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.halfPlanes_opposite

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.eventually_mem_region_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.eventually_mem_region_iff

/-- info: 'ComputationalGeometry.RawPolygon.shared_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.shared_same

/-- info: 'ComputationalGeometry.RawPolygon.shared_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.shared_opposite

/-- info: 'ComputationalGeometry.leftOf_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftOf_same

/-- info: 'ComputationalGeometry.leftOf_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.leftOf_opposite

/-- info: 'ComputationalGeometry.PolygonWithHoles.leftOf_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.leftOf_outer

/-- info: 'ComputationalGeometry.PolygonWithHoles.leftOf_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.leftOf_hole

/-- info: 'ComputationalGeometry.sector_subset_or_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.sector_subset_or_disjoint

/-- info: 'ComputationalGeometry.card_depart_eq_card_arrive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_depart_eq_card_arrive

/-- info: 'ComputationalGeometry.exists_next_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_next_edge

/-- info: 'ComputationalGeometry.card_eq_of_next_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_eq_of_next_edge

/-- info: 'ComputationalGeometry.exists_rings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_rings

/-- info: 'ComputationalGeometry.exists_rings_windingNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_rings_windingNumber

/-- info: 'ComputationalGeometry.exists_rings_signedArea2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_rings_signedArea2

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.frontier_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.frontier_region

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.mem_erode_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.mem_erode_region

/-- info: 'ComputationalGeometry.buffer_erode_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.buffer_erode_subset

/-- info: 'ComputationalGeometry.subset_erode_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.subset_erode_buffer

/-- info: 'ComputationalGeometry.erode_erode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.erode_erode

/-- info: 'ComputationalGeometry.PolygonWithHoles.centreOfMass_x_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.centreOfMass_x_mul

/-- info: 'ComputationalGeometry.PolygonWithHoles.centreOfMass_y_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.centreOfMass_y_mul

/-- info: 'ComputationalGeometry.PolygonWithHoles.windingSum_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.windingSum_eq_ite

/-- info: 'ComputationalGeometry.card_arrive_eq_card_depart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.card_arrive_eq_card_depart

/-- info: 'ComputationalGeometry.exists_rings_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_rings_of_boundary

/-- info: 'ComputationalGeometry.exists_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_arrangement

/-- info: 'ComputationalGeometry.Arrangement.leftIn_or_leftOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Arrangement.leftIn_or_leftOut

/-- info: 'ComputationalGeometry.Arrangement.card_arrive_eq_card_depart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Arrangement.card_arrive_eq_card_depart

/-- info: 'ComputationalGeometry.exists_rings_of_frontier_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_rings_of_frontier_subset

/-- info: 'ComputationalGeometry.Arrangement.sum_kept_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Arrangement.sum_kept_eq_ite

/-- info: 'ComputationalGeometry.exists_rings_winding_of_frontier_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.exists_rings_winding_of_frontier_subset

/-- info: 'ComputationalGeometry.RegionExpr.exists_rings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RegionExpr.exists_rings

/-- info: 'ComputationalGeometry.RawPolygon.isBounded_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isBounded_region

/-- info: 'ComputationalGeometry.RegionExpr.isBounded_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RegionExpr.isBounded_domain

/-- info: 'ComputationalGeometry.signedArea_circleRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.signedArea_circleRing

/-- info: 'ComputationalGeometry.signedArea_circleRing_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.signedArea_circleRing_lt

/-- info: 'ComputationalGeometry.signedArea_circleRing_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.signedArea_circleRing_strictMono

/-- info: 'ComputationalGeometry.circle_area_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.circle_area_sub_le

/-- info: 'ComputationalGeometry.RawPolygon.isCW_iff_sum_trapezoid_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.isCW_iff_sum_trapezoid_x

/-- info: 'ComputationalGeometry.haoHit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.haoHit_iff

/-- info: 'ComputationalGeometry.RawPolygon.odd_haoCount_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.odd_haoCount_iff

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.odd_haoCount_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.odd_haoCount_iff

/-- info: 'ComputationalGeometry.PolygonWithHoles.odd_haoCount_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.odd_haoCount_iff

/-- info: 'ComputationalGeometry.PolygonWithHoles.mem_region_iff_hao' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PolygonWithHoles.mem_region_iff_hao

/-- info: 'ComputationalGeometry.Simplify.exists_edge_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.exists_edge_near

/-- info: 'ComputationalGeometry.Simplify.isSimple_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.isSimple_chords

/-- info: 'ComputationalGeometry.Simplify.isSimple_simplifyRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Simplify.isSimple_simplifyRing

/-- info: 'ComputationalGeometry.RawPolygon.IsSimple.exists_simplify_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.IsSimple.exists_simplify_isSimple

/-- info: 'ComputationalGeometry.area_symmDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.area_symmDiff

/-- info: 'ComputationalGeometry.abs_area_sub_le_symmDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.abs_area_sub_le_symmDiff

/-- info: 'ComputationalGeometry.RawPolygon.signedArea2_swapAxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.RawPolygon.signedArea2_swapAxes

/-- info: 'ComputationalGeometry.Sweep.adjacent_iff_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Sweep.adjacent_iff_of_gap

/-- info: 'ComputationalGeometry.Sweep.exists_adjacent_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Sweep.exists_adjacent_before

/-- info: 'ComputationalGeometry.Sweep.adjacent_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Sweep.adjacent_before

/-- info: 'ComputationalGeometry.Sweep.start_of_adjacent_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.Sweep.start_of_adjacent_disjoint

/-- info: 'ComputationalGeometry.GridWalk.injOn_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.GridWalk.injOn_steps

/-- info: 'ComputationalGeometry.GridWalk.ncard_cellsOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.GridWalk.ncard_cellsOf_le
