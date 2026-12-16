(** Allard and Almgren (1976), Section 3, following (6).
    At a point where the reciprocal-density weight has its
    differentiated value, the upper density of the normalized
    measure is at most one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureDerivationContext PartialFunctionUP MeasureDerivates
  MetricClosedBalls CoveringFamilyUP CoveringFamilyLaws CenteredBallRelations CenteredBallRatioDomain
  CenteredFiniteDerivateRadiusLimits NullBallLocus EuclideanBallVolume MetricDensities MetricDensityNumericalBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds PositiveRadiusFiniteApproximation
  MeasureAlmostUP MeasureAlmostBasic MeasureDensity ContinuousRadonDensity NonnegativeDensityOriginalDerivate
  MeasurableFunctionUP PartialExtendedOrderLoci MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutNormalizedUpperDensity.
Variables (R : realType) (X : metricType R).
Variables (mu nu : set X -> \bar R) (a : X) (theta : R).
Local Notation B r := (@metric_open_ball R X a r).
Local Notation C r := (@metric_closed_ball R X a r).
Local Notation f r := ((nu (C r) / mu (C r))%E).
Local Notation g r := (@metric_ball_density R X 1 mu a r).
Local Notation ratio r := ((nu (B r)*(2*r)^-1%:E)%E).

Theorem allard_almgren_3_normalized_upper_density_of_derivate :
  is_derivation_measure mu -> is_measure nu -> 0 < theta ->
  partial_function_graph (metric_density 1 mu) a theta%:E ->
  partial_function_graph (measure_derivate nu mu (@centered_closed_ball_relation R X)) a theta^-1%:E ->
  (positive_radius_upper_limit (fun r => ratio r) <= 1)%E.
Proof.
move=> derived_mu measure_nu theta0 [density_upper _] derivative.
have measure_mu := derivation_measure_law derived_mu.
have derivative_upper := (centered_finite_derivate_radius_limits derived_mu derivative).1.
have outside := @centered_derivate_outside_null_ball_points R X mu nu a theta^-1%:E measure_mu derivative.
have ratio_product r : 0 < r -> (ratio r <= f r*g r)%E.
  move=> r0.
  have mass_positive := @outside_null_ball_points_positive R X mu a r measure_mu outside r0.
  have mass_finite : mu (C r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    exact: (@derivation_measure_bounded_finite R X mu derived_mu _ (@covering_closed_ball_bounded R X a r (ltW r0))).
  pose b := fine (mu (C r)).
  have mass_value : mu (C r) = b%:E by rewrite /b fineK.
  have b0 : 0 < b by move: mass_positive; rewrite mass_value lte_fin.
  have cancel : (b^-1%:E * b%:E = 1)%E by rewrite -EFinM mulVf ?gt_eqF.
  rewrite /metric_ball_density mass_value inver (gt_eqF b0) -muleA (muleA _ (b%:E) _) cancel mul1e.
  have two0 : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
  rewrite euclidean_unit_ball_volume1 expr1 inver (gt_eqF two0).
  have mono := @measure_mono R X nu measure_nu (B r) (C r) (fun z hz => ltW hz).
  have coef0 : (0 <= (2*r)^-1%:E)%E by rewrite lee_fin invr_ge0 mulr_ge0 ?ler0n ?ltW.
  exact: (lee_wpmul2r coef0 mono).
have cap e : 0 < e -> exists d, 0 < d /\ forall r, 0 < r < d -> (ratio r <= (1+e)%:E)%E.
  move=> e0.
  have reciprocal0 : 0 < theta^-1 by rewrite invr_gt0.
  pose b := theta^-1+theta+1.
  have b0 : 0 < b by rewrite /b; lra.
  pose t := Num.min 1 (e/b).
  have t0 : 0 < t by rewrite /t lt_min ltr01 divr_gt0.
  have t1 : t <= 1 by rewrite /t ge_min lexx.
  have te : t <= e/b by rewrite /t ge_min lexx orbT.
  have times := ler_wpM2r (ltW b0) te.
  rewrite divfK ?gt_eqF // in times.
  have square := ler_wpM2l (ltW t0) t1.
  rewrite mulr1 in square.
  have product : (theta^-1+t)*(theta+t) <= 1+e.
    have expanded : (theta^-1+t)*(theta+t) = theta^-1*theta+theta^-1*t+t*theta+t*t by ring.
    rewrite expanded mulVf ?gt_eqF //.
    rewrite /b in times; nra.
  have [d1 [d10 cap_f]] := @positive_radius_upper_finite_approximation R (fun r => f r) theta^-1 t
    (ltac:(by rewrite derivative_upper)) t0.
  have [d2 [d20 cap_g]] := @positive_radius_upper_finite_approximation R (fun r => g r) theta t
    (ltac:(by rewrite /upper_metric_density in density_upper; rewrite density_upper)) t0.
  exists (Num.min d1 d2); split; first by rewrite lt_min d10 d20.
  move=> r /andP[r0 near].
  move: near; rewrite lt_min=> /andP[r1 r2].
  have c1 := cap_f r (andb_true_intro (conj r0 r1)).
  have c2 := cap_g r (andb_true_intro (conj r0 r2)).
  have g0 := @metric_ball_density_nonnegative R X 1 mu a r measure_mu r0.
  have fmax0 : (0 <= (theta^-1+t)%:E)%E by rewrite lee_fin addr_ge0 ?ltW.
  apply: le_trans (ratio_product r r0) _.
  apply: le_trans (lee_wpmul2r g0 c1) _.
  apply: le_trans (lee_wpmul2l fmax0 c2) _.
  by rewrite -EFinM lee_fin.
pose upper := positive_radius_upper_limit (fun r => ratio r).
rewrite leNgt; apply/negP=> too_large.
change (is_true ((1 < upper)%E)) in too_large.
have [e [e0 large]] : exists e : R, 0 < e /\ ((1+e)%:E < upper)%E.
  case: upper too_large=> [u| |] applicable.
  - rewrite lte_fin in applicable.
    exists ((u-1)/2); split; first by rewrite divr_gt0 ?subr_gt0 ?ltr0n.
    by rewrite lte_fin; lra.
  - by exists 1; split; [exact: ltr01|rewrite ltry].
  by rewrite ltNge leNye in applicable.
have [d [d0 limited]] := cap e e0.
have lim := @positive_radius_upper_eventual_bound R (fun r => ratio r) (1+e)%:E d d0 limited.
by move: (lt_le_trans large lim); rewrite ltxx.
Qed.

End SphericalCutNormalizedUpperDensity.

Section SphericalCutNormalizedAlmostEverywhere.
Variables (R : realType) (X : metricType R).
Variables (mu : set X -> \bar R) (theta : X -> R).
Local Notation h := (real_total_integrand (fun x => (theta x)^-1)).
Local Notation nu := (measure_with_density mu h).
Local Notation V := (@centered_closed_ball_relation R X).

Theorem allard_almgren_3_normalized_upper_density_almost_everywhere :
  is_measure_derivation_context mu V -> is_measure_measurable_function mu h ->
  (forall A, metric_set_bounded A -> measure_measurable mu A ->
    exists c : R, is_measure_subset_integral mu A h c%:E) ->
  measure_almost_everywhere mu [set a | 0 < theta a /\
    partial_function_graph (metric_density 1 mu) a (theta a)%:E] ->
  measure_almost_everywhere mu [set a |
    (positive_radius_upper_limit (fun r => (nu (@metric_open_ball R X a r)*(2*r)^-1%:E)%E) <= 1)%E].
Proof.
move=> context measured locally_integrable density.
have derived_mu := derivation_context_measure context.
have measure_mu := derivation_measure_law derived_mu.
have h0 : measure_almost_everywhere mu (partial_extended_nonnegative_locus h).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ density)=> a [theta0 _].
  exists (theta a)^-1%:E; split.
  - by rewrite real_total_integrand_graph.
  by rewrite lee_fin invr_ge0 ltW.
have measure_nu := @measure_with_density_is_measure R X mu measure_mu h h0.
have derivative := @nonnegative_density_original_derivate R X mu V h context measured h0 locally_integrable.
apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _
  (measure_almost_everywhere_and measure_mu density derivative))=> a [[theta0 original] [z [diff value]]].
rewrite real_total_integrand_graph in value.
rewrite -value in diff.
exact: (@allard_almgren_3_normalized_upper_density_of_derivate R X mu nu a (theta a)
  derived_mu measure_nu theta0 original diff).
Qed.

End SphericalCutNormalizedAlmostEverywhere.
