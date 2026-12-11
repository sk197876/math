(** Federer (1969), 4.2.15, p. 411: a small density gives
    arbitrarily small radii with the required small ball mass. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import MetricDensities PositiveRadiusLimits
  EuclideanBallVolume MetricDensityNumericalBounds
  MeasureUP MeasureBasic MetricClosedBalls ExtendedRealBoundsUP
  ExtendedRealBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_boundary_density_small_ball]: the small-density
    condition in Federer 4.2.15, p. 411, gives the ball estimate at
    arbitrarily small radii even for the lower density. *)
Lemma nu_boundary_density_small_ball (R : realType) (X : metricType R)
    m (mu : set X -> \bar R) x (c delta : R) :
  is_measure mu -> 0 < c -> 0 < delta ->
  (lower_metric_density m mu x <
      (c ^+ m / (2 * euclidean_unit_ball_volume R m))%:E)%E ->
  exists r, 0 < r < delta /\ (mu (metric_closed_ball x r) < ((c * r)^+m)%:E)%E.
Proof.
move=> hm hc hd hLow.
pose alpha := euclidean_unit_ball_volume R m.
pose eta := c ^+ m / (2 * alpha).
have [hAlpha0 hAlpha] := euclidean_unit_ball_volumeE R m.
have hEta : 0 < eta by rewrite /eta divr_gt0 ?mulr_gt0 ?exprn_gt0.
have [r [hr hD]] : exists r, 0 < r < delta /\
    (metric_ball_density m mu x r < eta%:E)%E.
  apply: contrapT=> hNo; move: hLow; rewrite ltNge => /negP; apply.
  rewrite /lower_metric_density -/eta.
  apply: le_trans _ (positive_radius_lower_ge_level _ hd).
  apply: extended_real_inf_greatest => v [r [hr ->]].
  rewrite leNgt; apply/negP=> hV.
  by apply: hNo; exists r.
exists r; split=> //.
have /andP [hr0 _] := hr.
have hM := @metric_ball_density_value_bound R X m mu x r eta hr0 (ltW hD).
have hPos : 0 < c ^+ m * r ^+ m by rewrite mulr_gt0 ?exprn_gt0.
apply: le_lt_trans hM _.
rewrite lte_fin /eta exprMn.
have -> : c ^+ m / (2 * alpha) * (alpha * r ^+ m) =
    c ^+ m * r ^+ m / 2.
  by field; rewrite gt_eqF.
lra.
Qed.
