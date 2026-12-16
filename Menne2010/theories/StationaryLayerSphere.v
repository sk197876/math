(** Menne (2010), proof of Lemma 3.7, p. 383. The sphere
    of a positive radius less than one has zero mass for
    every stationary integral varifold in the parallel-plane
    family. This is the boundary step in the continuity
    of the mass of a varying closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanBallVolume RealPower CoveringFamilyUP MetricClosedBalls HausdorffMeasure HausdorffClosedCoverAgreement
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureSupport
  RadonSupport BorelRegularMeasureUP ScalarHalfOpenRectangles.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRectifiableSeries.
From Menne2010 Require Import StationaryLayerSupport StationaryLayerBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLayerSphere.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation B r := (@metric_open_ball R X (0:X) r).
Local Notation C r := (@metric_closed_ball R X (0:X) r).
Local Notation U := (B 1).
Local Notation H := (@hausdorff_measure R X k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R n k).
Local Notation P := (set_val T : Hom E E).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Local Notation layer y := [set x : X | P (x-y) = x-y].

Theorem menne_3_7_stationary_sphere_null r :
  (0 < k)%N -> 0 < r < 1 ->
  is_integral_varifold V -> is_stationary_in V U ->
  measure_almost_everywhere_on V
    (@grassmann_bundle_point R n k @^-1` U) [set z : GB | z.2 = T] ->
  mu (C r `\` B r) = 0%E.
Proof.
move=> k0 /andP [r0 r1] is_V stationary plane.
have is_H := @hausdorff_measure_is_measure R X k.
have regular_H := @hausdorff_measure_borel_regular R X k.
have [measure_mu radon_mu] := allard_3_1 is_V.1.
have [F [_ in_kernel covers slices]] :=
  @menne_3_7_stationary_layer_support R k l V T r is_V r1 stationary plane.
pose sphere := C r `\` B r.
pose part y := layer y `&` sphere.
have null_layer y : y \in F -> mu (part y) = 0%E.
  move=> Fy.
  have [m [_ value]] := slices y Fy.
  have in_domain : part y `<=` U `&` layer y.
    move=> x [on_layer [in_ball _]]; split=> //.
    exact: le_lt_trans in_ball r1.
  rewrite (value _ in_domain).
  pose rho := measure_restrict H (layer y).
  have equal := @menne_3_7_stationary_layer_no_boundary_mass R n k T y r k0 (in_kernel y Fy) r0.
  have open_measurable : measure_measurable rho (B r).
    apply: measure_restrict_measurable.
    exact: (borel_regular_open_measurable regular_H (@metric_open_ball_open R X 0 r)).
  have sub : B r `<=` C r by move=> x; exact: ltW.
  have [_ volume] := @menne_3_7_stationary_layer_ball_volume R n k T y r k0 (in_kernel y Fy) r0.
  have finite : rho (B r) \is a fin_num.
    by rewrite /rho /measure_restrict volume.
  have null := @finite_equal_measure_difference_null R X rho (C r) (B r)
    sub open_measurable equal finite.
  by change ((m%:R%:E * rho sphere)%E = 0%E); rewrite null mule0.
have null_union : mu (\bigcup_(y in [set` F]) part y) = 0%E.
  apply: (@measure_null_countable_union R X X mu measure_mu [set` F] part).
  - exact: finite_set_countable (finite_fset F).
  - exact: null_layer.
have null_outside := @radon_support_complement_null R X mu measure_mu radon_mu.
apply: (measure_null_subset measure_mu _ (measure_null_union measure_mu null_outside null_union)).
move=> x in_sphere; case: (pselect (S x))=> Sx; last by left.
have [y [Fy fit]] := covers x in_sphere.1 Sx.
by right; exists y=> //; split.
Qed.

End StationaryLayerSphere.
