(** Menne (2010), proof of Lemma 3.15(6), pp. 397–398.
    Apply the transverse estimate of (4) to a nearby full fibre.
    Observation (i) follows from the estimate on the distance to
    the horizontal planes over the matched comparison atoms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric Hom CoveringFamilyUP MeasureSupport MetricSetDistanceUP.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement
  Approximation315PlaneSupport Approximation315PlaneDistance.
From Menne2012 Require Import Approximation315CoordinateSections Lemma57Geometry
  ProjectionPairGeometry Approximation315Graph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightNear.
Variables (R : realType) (n m Q : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation E := (R_n R (n+m)).
Variables (T : projection_grassmann R (n+m) n)
  (p : Hom E (R_n R n)) (q : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T p q.
Local Notation N := (inner_norm IP).
Local Notation Tm := (set_val T : Hom E E).

Lemma menne_3_15_height_near_geometry (L : R) (x x' : X) :
  N ((x'-x)-Tm (x'-x)) <= L*N (Tm (x'-x)) ->
  mdist x x' <= (1+L)*mdist (p x : Y) (p x') /\
  mdist (q x : Z) (q x') <= L*mdist (p x : Y) (p x').
Proof.
move=> transverse.
have [hT hperp _] := menne_projection_norms projections (x'-x).
have [p_dist q_dist] := @menne_projection_distanceE R n m p q x x'.
rewrite hT hperp -p_dist -q_dist in transverse.
split; last exact: transverse.
have hsplit := menne_projection_norm_split projections (x'-x).
rewrite -p_dist -q_dist in hsplit.
rewrite inner_metric_distanceE -inner_normN opprB.
apply: le_trans hsplit _.
by rewrite mulrDl mul1r lerD2l.
Qed.

Variables (F S : menne_multiple_point_space Z Q) (d : X -> R).
Hypothesis distance : is_metric_set_distance (measure_support (menne_qvalued_plane q S)) d.

Theorem menne_3_15_height_near (x x' : X) (L : R) :
  menne_qpoint_support F (q x' : Z) ->
  N ((x'-x)-Tm (x'-x)) <= L*N (Tm (x'-x)) ->
  d x <= L*mdist (p x : Y) (p x') + menne_matching_distance F S.
Proof.
move=> atom near.
have [j [k [pj [pk [qj [qk [norm_j [norm_k inverse]]]]]]]] :=
  menne_3_14_coordinate_sections projections.
pose join (y : Y) (z : Z) := (j y + k z : X).
have join_p y z : p (join y z) = y by rewrite /join linearD /= pj pk addr0.
have join_q y z : q (join y z) = z by rewrite /join linearD /= qj qk add0r.
have isometry_h z y y' : mdist (join y z) (join y' z) = mdist y y'.
  rewrite !inner_metric_distanceE /join opprD addrACA subrr addr0.
  by rewrite -linearB /= norm_j.
have isometry_v y z z' : mdist (join y z) (join y z') = mdist z z'.
  rewrite !inner_metric_distanceE /join opprD addrACA subrr add0r.
  by rewrite -linearB /= norm_k.
have bound := @menne_3_15_plane_distance R n m Q p q join join_p join_q inverse
  isometry_h isometry_v F S d distance x x' atom.
apply: le_trans bound _.
rewrite lerD2r; exact: (menne_3_15_height_near_geometry near).2.
Qed.

End HeightNear.
