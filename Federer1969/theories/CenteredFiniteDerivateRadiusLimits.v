(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): use the
    preceding differentiation theorem on the scalar
    multiplicity. This supporting conversion takes
    the actual centered-ball derivate of 2.9.1,
    p. 153, to the full positive-radius
    limit, keeping its original partial quotients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import PartialFunctionUP MeasureUP MeasureDerivationContext
  MeasureDerivates CenteredBallRelations CenteredBallRatioDomain NullBallLocus
  CoveringFiniteLimitBounds CoveringFamilyUP CoveringFamilyLaws MetricClosedBalls
  MetricDiameterUP MetricDiameter PositiveRadiusLimits PositiveRadiusLimitBounds
  PositiveRadiusLowerApproximation ExtendedScaledErrorBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

(** Source for [centered_finite_derivate_radius_limits]:
    the original scalar differentiation step in
    4.1.28, p. 386, through the
    centered relation of 2.9.15, pp. 160--161.
    Every positive-radius denominator is proved
    positive and finite from the actual derivate.
    The numerator need not be finite in advance. *)
Theorem centered_finite_derivate_radius_limits (R : realType)
    (X : metricType R) (mu nu : set X -> \bar R) (a : X) (q : R) :
  is_derivation_measure mu ->
  partial_function_graph
    (measure_derivate nu mu (@centered_closed_ball_relation R X)) a q%:E ->
  positive_radius_upper_limit
    (fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r)) = q%:E /\
  positive_radius_lower_limit
    (fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r)) = q%:E.
Proof.
move=> hMu hDerivate.
pose f := fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r).
have hOutside := @centered_derivate_outside_null_ball_points R X mu nu a q%:E
  (derivation_measure_law hMu) hDerivate.
have hSmall (e : R) (hE : (0 < e)%R) :
    exists delta : R, (0 < delta)%R /\ forall r, (0 < r < delta)%R ->
      (q-e)%R%:E < f r /\ f r < (q+e)%R%:E.
  have [d [hD hAt]] := @covering_finite_limit_small_values R X
    (@centered_closed_ball_relation R X) (measure_ratio_function nu mu)
    a q e hDerivate hE.
  pose delta := (d/3)%R.
  have hDelta : (0 < delta)%R by rewrite /delta divr_gt0 // ltr0n.
  exists delta; split=> // r /andP[hR hSmallR].
  have hDiameter : extended_metric_diameter (metric_closed_ball a r) < d%:E.
    have hTwice : (r+r < d)%R by rewrite /delta in hSmallR; lra.
    have hStrict : (r+r)%R%:E < d%:E by rewrite lte_fin.
    apply: le_lt_trans _ hStrict.
    apply: (metric_diameter_least (extended_metric_diameter_specification _)).
    - rewrite lee_fin; exact: addr_ge0 (ltW hR) (ltW hR).
    - move=> x y hX hY; rewrite lee_fin.
      exact: metric_closed_ball_diameter_bound hX hY.
  have hRelation : centered_closed_ball_relation a (metric_closed_ball a r).
    by exists r.
  have hRatio := @centered_ball_ratio_positive_domain R X mu nu a r hMu hOutside hR.
  exact: hAt _ _ hRelation hDiameter hRatio.
have hUpper : positive_radius_upper_limit f <= q%:E.
  apply: (@extended_upper_bound_from_scaled_errors R
    (positive_radius_upper_limit f) q 1%R (@ler01 R)) => e hE.
  rewrite mul1r.
  have [d [hD hAt]] := hSmall e hE.
  apply: (@positive_radius_upper_eventual_bound R f (q+e)%R%:E d hD) => r hR.
  exact: ltW (hAt r hR).2.
have hLower : q%:E <= positive_radius_lower_limit f.
  apply: positive_radius_lower_approximate_bound => e hE.
  have [d [hD hAt]] := hSmall e hE.
  exists d; split=> // r hR; exact: ltW (hAt r hR).1.
have hOrder := positive_radius_limits_ordered f.
split; apply/eqP; rewrite eq_le; apply/andP; split.
- exact hUpper.
- exact: le_trans hLower hOrder.
- exact: le_trans hOrder hUpper.
- exact hLower.
Qed.
