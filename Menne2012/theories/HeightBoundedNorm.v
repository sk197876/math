(** Menne (2012), proof of Lemma 5.7(8), p. 35. A bounded
    comparison height on a finite base measure has finite
    first-exponent and essential norms. These finiteness
    properties permit the use of Federer 2.4.17 at infinity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureSubsetConstantIntegral MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral
  MeasureEssentialNorm MeasureLpNorm MeasureEssentialNormUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci PartialNormPower
  SummableRealFunctionUP ExtendedRealOrderTopology ExtendedPositivePower
  RealPower TotalScalarLpUP RealNormUP NormMetric.
From Menne2010 Require Import HeightLayerNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedHeightNorm.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Variable f : X -> R.
Local Notation meas := (@is_measure_measurable_function R X
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu (total_scalar_function f)).

Theorem menne_bounded_height_norms (M : R) :
  is_measure mu -> (mu setT < +oo)%E -> meas -> 0 <= M ->
  measure_almost_everywhere mu [set x | 0 <= f x <= M] ->
  (forall x, 0 <= f x) ->
  (measure_lp_norm mu (fun x : R => `|x|%R) 1 (total_scalar_function f) < +oo)%E /\
  (measure_essential_norm mu (fun x : R => `|x|%R) (total_scalar_function f) <= M%:E)%E.
Proof.
move=> measure_mu finite_mu measurable M0 bounded f0.
have [a [f_integral norm_f]] := @menne_nonnegative_height_norm_integral R X mu f 1
  measure_mu (lexx 1) measurable f0.
have constant := @measure_nonnegative_constant_subset_integral R X mu setT M%:E
  measure_mu (measure_measurable_whole measure_mu) (ltac:(by rewrite lee_fin)).
have integral_M : is_measure_integral mu (real_total_integrand (fun _ : X => M)) (M%:E*mu setT)%E.
  apply: (measure_integral_graph_equivalent _ constant)=> x v.
  rewrite (@partial_function_zero_extension_on X (extended_real_line R) 0 setT _ x v Logic.I)
    real_total_integrand_graph.
  by [].
have bound : (a <= M%:E*mu setT)%E.
  apply: (measure_integral_monotone measure_mu f_integral integral_M).
  apply: (measure_almost_everywhere_mono measure_mu _ bounded)=> x /andP [hx0 hxM].
  exists (f x)%:E,M%:E; split.
  - by rewrite real_total_integrand_graph real_power_one_exponent.
  - by split; [rewrite real_total_integrand_graph | rewrite lee_fin].
split.
- have mu_finite : mu setT \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  have bound_finite : (M%:E*mu setT < +oo)%E by rewrite -(fineK mu_finite) -EFinM ltey.
  rewrite norm_f invr1 extended_positive_power_one; first exact: le_lt_trans bound bound_finite.
  have lb := @measure_lower_integral_unique R X mu _ _ a
    (measure_lower_integral_specification mu _) f_integral.2.2.
  rewrite -lb; apply: (@measure_lower_integral_nonnegative R X mu measure_mu).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
  exists (real_power (f x) 1)%:E; by split; rewrite ?real_total_integrand_graph // lee_fin real_power_nonnegative.
- apply: measure_essential_norm_bound; split; first by rewrite lee_fin.
  apply: (@measure_null_subset R X mu measure_mu _ (~` [set x | 0 <= f x <= M]) _ bounded).
  move=> x [v [value large]] /andP [fx0 fxM].
  change (f x = v) in value.
  change (is_true ((`|v|%R)%:E > M%:E)%E) in large.
  by move: large; rewrite -value lte_fin ger0_norm // ltNge fxM.
Qed.

End BoundedHeightNorm.
