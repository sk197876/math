(** Menne (2010), proof of Lemma 3.15(6), pp. 396–398, and
    Menne (2012), proof of Lemma 5.7(8), pp. 33–34. Integrate
    domination of the strict superlevel masses. The functions
    can be the powers of the nonnegative heights. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  MeasureTotalPositiveScale PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  SummableRealFunctionUP CountablyMeasurableUP LebesgueScalarMeasure.
From Menne2010 Require Import HeightLayerIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LayerComparison.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu)
  (countable_mu : measure_countably_measurable mu setT)
  (countable_nu : measure_countably_measurable nu setT).
Variables (f : X -> R) (g : Y -> R).
Hypotheses (f0 : forall x, 0 <= f x) (g0 : forall y, 0 <= g y)
  (meas_f : forall t : R, 0 < t -> measure_measurable mu [set x | t < f x])
  (meas_g : forall t : R, 0 < t -> measure_measurable nu [set y | t < g y]).

Theorem menne_nonnegative_layer_comparison (c : R) a b :
  0 < c ->
  (forall t : R, 0 < t -> (mu [set x | (t < f x)%R] <= c%:E * nu [set y | (t < g y)%R])%E) ->
  is_measure_integral mu (real_total_integrand f) a ->
  is_measure_integral nu (real_total_integrand g) b ->
  (a <= c%:E*b)%E.
Proof.
move=> c0 compare f_int g_int.
pose L := @lebesgue_scalar_measure R.
pose F (t : real_line_metric R) :=
  (if 0 < t then mu [set x | t < f x] else 0%E : extended_real_line R).
pose G (t : real_line_metric R) :=
  (if 0 < t then nu [set y | t < g y] else 0%E : extended_real_line R).
have hL := lebesgue_scalar_is_measure R.
have hf : is_measure_integral L (partial_function_total F) a.
  exact: (@menne_nonnegative_layer_integral R X mu measure_mu countable_mu f f0 meas_f a f_int).
have hg : is_measure_integral L (partial_function_total G) b.
  exact: (@menne_nonnegative_layer_integral R Y nu measure_nu countable_nu g g0 meas_g b g_int).
have hg_scale := measure_total_positive_scale_integral hL c0 hg.
apply: (measure_integral_monotone hL hf hg_scale).
apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> t _.
exists (F t), (c%:E*G t)%E; split; first by [].
split; first by [].
by rewrite /F /G; case: (ltP 0 t)=> [tp|tn]; [exact: compare | rewrite mule0].
Qed.

End LayerComparison.
