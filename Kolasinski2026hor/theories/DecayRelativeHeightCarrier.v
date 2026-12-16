(** Kolasiński, Lemma 9.21. The density lower bound, stationarity
    and the first tilt bound give full weight to Menne's set H in
    the cylinder of radius and height r. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanBallVolume
  CoveringFamilyUP MetricClosedBalls MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  ExtendedPositivePower.
From Menne2010 Require Import ApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightCarrier.
Variables (R : realType) (k l : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (k+l))).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Variables (mu variation tilt : set X -> \bar R) (C : set X) (r epsilon delta : R).
Local Notation Y x := (@metric_open_ball R X x (2*r)).
Local Notation B x t := (@metric_closed_ball R X x t).
Local Notation H := (@menne_3_15_H R k l mu variation tilt C r epsilon delta).

Theorem mk2_9_21_relative_height_carrier :
  is_measure mu -> 0 <= epsilon -> delta <= 1 ->
  (forall x, C x -> variation (Y x) = 0%E) ->
  measure_almost_everywhere mu [set x | C x ->
    (tilt (Y x) <= epsilon%:E * mu (Y x))%E /\
    forall t, 0 < t < 2*r -> ((omega*t^+k)%:E <= mu (B x t))%E] ->
  mu (C `\` H) = 0%E.
Proof.
move=> measure_mu epsilon0 delta1 stationary good.
apply: (@measure_null_subset R X mu measure_mu _ _ _ good).
move=> x [inside outside] at_x.
have [tilt_bound mass] := at_x inside.
apply: outside; split; first exact inside.
split.
  rewrite (stationary x inside); apply: mule_ge0.
  - by rewrite lee_fin.
  exact: extended_positive_power_nonnegative.
split; first exact tilt_bound.
move=> t range.
apply: le_trans _ (mass t range); rewrite lee_fin -mulrA.
have factor0 : 0 <= omega*t^+k.
  exact: mulr_ge0 (ltW (euclidean_unit_ball_volumeE R k).2) (exprn_ge0 k (ltW (andP range).1)).
by have bound := @ler_wpM2r R _ factor0 _ _ delta1; rewrite mul1r in bound.
Qed.

End DecayRelativeHeightCarrier.
