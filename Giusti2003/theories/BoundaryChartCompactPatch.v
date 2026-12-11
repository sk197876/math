(** Giusti (2003), section 10.3, the regular-boundary argument.
    A closed round patch of radius r/3 is compact and lies inside
    the smooth strip of the spherical chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit FiniteCoordinates
  InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric EuclideanNormClosedBalls MetricClosedBalls
  EuclideanDistributionMeasureContext.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryHalfBall.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartCompactPatch.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation K := [set x : E | NX x <= r/3].
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).

Theorem giusti_10_13_chart_compact_round_patch :
  compact K /\ K `<=` strip /\ K 0.
Proof.
have hr3 : 0 < r/3 by rewrite divr_gt0 ?ltr0n.
have e3 : r/3 < r/2 by lra.
have e2 : r/2 < r by lra.
split.
- have hK0 := @euclidean_norm_closed_ball_compact R m (0:XT) (r/3).
  have hImg := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hK0.
  have eK : ((fun x : XT => (x : E)) @` metric_closed_ball (0:XT) (r/3)) = K.
    apply/seteqP; split=> x.
    + move=> [y hy <-].
      rewrite euclidean_norm_closed_ballE in hy.
      change (is_true (NX (y-0) <= r/3)) in hy.
      change (is_true (NX y <= r/3)).
      by rewrite subr0 in hy.
    move=> hx; exists (x : XT)=> //.
    rewrite euclidean_norm_closed_ballE.
    by change (is_true (NX (x-0) <= r/3)); rewrite subr0.
  by rewrite eK in hImg.
split; last by change (is_true (NX (0:X) <= r/3)); rewrite inner_norm0 ltW.
move=> x hx.
have hXnorm : `|x : E| < r/2.
  rewrite inner_norm_topologyE.
  exact: le_lt_trans hx e3.
have e := @euclidean_splitK R n x.
set zx := @euclidean_split R n x in e.
have hJ : `|(@euclidean_join R n zx) : E| < r/2 by rewrite e.
have [hz _] := @giusti_8_5_flat_half_ball_coordinates R n r zx.1 zx.2 hJ.
change (is_true (inner_norm (@euclidean_inner_productP R n) (@coordinate_tail R n x) < r)).
rewrite -inner_norm_topologyE.
exact: lt_trans hz e2.
Qed.
End BoundaryChartCompactPatch.
