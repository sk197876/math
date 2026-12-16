(** O'Neil (1963), Lemma 1.4 and Theorem 2.6. A uniform bound
    for the outer part of the order-one kernel gives a bound for
    its convolution with a nonnegative integrable function. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  EssentialKernelRadialPowerIntegral RealPower MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  RealTotalCharacteristicBounds VectorDaniellPairingMeasurability.
From ONeil1963 Require Import EuclideanKernelTruncation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionFar.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation kernel x := (real_power (inner_norm IP x) (1-m%:R)).
Local Notation near r := (@essential_kernel_ball_power_integrand R m (1-m%:R) r).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Variable f : E -> R.
Local Notation integrand r x := (fun y : E => f y*(kernel (x-y)-near r (x-y))).

Theorem oneil_2_6_outer_convolution_bound (r a : R) (x : E) :
  (1 < m)%N -> 0 < r -> (forall y, 0 <= f y) ->
  is_measure_integral mu (real_total_integrand f) a%:E ->
  is_measure_measurable_function mu (real_total_integrand (integrand r x)) ->
  exists b : R, is_measure_integral mu (real_total_integrand (integrand r x)) b%:E /\
    0 <= b <= a*real_power r (1-m%:R).
Proof.
move=> m1 r0 f0 int_f measured_section.
pose cap := real_power r (1-m%:R).
have bound y := andP (@oneil_2_6_order_one_kernel_far_bound R m (x-y) r m1 r0).
have section0 y : 0 <= integrand r x y := mulr_ge0 (f0 y) (bound y).1.
have dominated y : `|integrand r x y| <= cap*f y.
  rewrite (ger0_norm (section0 y)) [cap*f y]mulrC.
  exact: (@ler_wpM2l R (f y) (f0 y) _ _ (bound y).2).
have majorant := @real_total_integral_scale R E mu measure_mu f a cap int_f.
have [b [value upper]] := @real_total_dominated_integral R E mu measure_mu (integrand r x)
  (fun y => cap*f y) (cap*a) measured_section majorant dominated.
have b0 : 0 <= b.
  rewrite -lee_fin (measure_lower_integral_unique value.2.2 (measure_lower_integral_specification mu _)).
  exact: (@measure_lower_integral_nonnegative R E mu measure_mu _
    (@real_total_nonnegative_almost R E mu measure_mu (integrand r x) section0)).
exists b; split; first exact value.
rewrite b0 /= (mulrC a cap).
by rewrite (ger0_norm b0) in upper.
Qed.

End EuclideanConvolutionFar.
