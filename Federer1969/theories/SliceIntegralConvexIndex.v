(** Federer (1969), 4.1.16, pp. 373–374, and 4.1.29, p. 386.
    The convex hull of a simplex and its time cylinder supply exact
    retract indices for the polyhedral images used in 4.3.11, p. 448. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet EuclideanSubmanifoldUP LipschitzNeighbourhoodRetractUP
  InnerConvex EuclideanConvexNearestMapSealed EuclideanConvexNearestMapUP
  EuclideanConvexNearestMapLaws EuclideanConvexNearestMapOwnNorm EuclideanCompactNearestMap
  ConvexHullUP ConvexHull PolyhedralCurrentGenerators PolyhedralSimplexUnion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

Section SliceIntegralConvexIndex.
Variable R : realType.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.

(** Source for [slice_integral_convex_index_retract]: the nearest-point
    map of 4.1.16, p. 373, satisfies the neighbourhood retraction
    conditions of 4.1.29, p. 386. *)
Lemma slice_integral_convex_index_retract (K : smooth_compact_set hNX U) :
  smooth_compact_carrier K !=set0 -> is_inner_convex (smooth_compact_carrier K) ->
  @is_metric_lipschitz_neighbourhood_retract R XT U (smooth_compact_carrier K).
Proof.
move=> hK hConvex.
pose A := smooth_compact_carrier K.
pose p := @euclidean_compact_convex_nearest_map R N A
  (smooth_compact_is_compact K) hK hConvex.
have hp := @euclidean_compact_convex_nearest_map_laws R N A
  (smooth_compact_is_compact K) hK hConvex.
exists U,p; split.
- constructor.
  + exists setT; by rewrite setIT; split; first exact: openT.
  + exact: smooth_compact_in_domain.
  + by move=> x _; exact: (@euclidean_convex_nearest_map_range R N A p hp x).
  + exact: (@euclidean_convex_nearest_map_fixed R N A p hp).
- exact: (@euclidean_convex_nearest_map_own_norm_lipschitz R N A p hp hConvex U).
Qed.

(** Source for [slice_integral_simplex_compact_index]: the compact
    generator hull in 4.1.22, p. 379, using 2.10.21, p. 184. *)
Definition slice_integral_simplex_compact_index m (v : 'I_(m.+1) -> X)
    (hHull : @polyhedral_simplex_vertex_hull R N m v `<=` U) :
    smooth_compact_set hNX U :=
  @Build_smooth_compact_set R X NX hNX U
    (@polyhedral_simplex_vertex_hull R N m v) hHull
    (@polyhedral_simplex_full_hull_compact R N m v).

(** Source for [slice_integral_simplex_index_retract]: apply 4.1.16,
    p. 373, to the full hull of the generator of 4.1.22, p. 379. *)
Lemma slice_integral_simplex_index_retract m (v : 'I_(m.+1) -> X) hHull :
  @is_metric_lipschitz_neighbourhood_retract R XT U
    (smooth_compact_carrier (@slice_integral_simplex_compact_index m v hHull)).
Proof.
apply: slice_integral_convex_index_retract.
- exists (v ord0); apply: convex_hull_includes; by exists ord0.
- exact: convex_hull_convex.
Qed.
End SliceIntegralConvexIndex.
