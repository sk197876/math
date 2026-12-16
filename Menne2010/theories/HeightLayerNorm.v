(** Menne (2010), proof of Lemma 3.15(6), pp. 396–398, and
    Menne (2012), proof of Lemma 5.7(8), pp. 33–34. Apply
    the comparison of the powered integrals to the public
    finite-exponent Lebesgue norms of the two heights. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  CountablyMeasurableUP MeasurableFunctionUP MeasureLpNormUP MeasureLpNorm
  TotalScalarLpUP TotalScalarThresholdSets PartialNormPower PartialFunctionUP
  SummableRealFunctionUP RealNormUP NormMetric RealPower ExtendedPositivePower.
From Menne2010 Require Import HeightLayerLp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightLayerNorm.
Variable R : realType.
Local Notation abs := (fun x : R => `|x|).
Local Notation meas T mu f := (@is_measure_measurable_function R T
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  mu (total_scalar_function f)).

Lemma menne_nonnegative_height_norm_integral (T : choiceType) (mu : set T -> \bar R)
    (f : T -> R) (p : R) :
  is_measure mu -> 1 <= p ->
  meas T mu f ->
  (forall x, 0 <= f x) ->
  exists a,
    is_measure_integral mu (real_total_integrand (fun x => real_power (f x) p)) a /\
    measure_lp_norm mu abs p (total_scalar_function f) = extended_positive_power a p^-1.
Proof.
move=> measure_mu p1 measurable sign.
have [_ [a [integral normE]]] := @measure_lp_norm_specification R T R^o abs
  (scalar_absolute_value_norm R) mu p (total_scalar_function f) measure_mu p1 measurable.
exists a; split; last exact: normE.
apply: (@measure_integral_graph_equivalent R T mu _ _ a _ integral)=> x y.
rewrite real_total_integrand_graph; split.
- by move=> [z [hz bound]]; change (f x = z) in hz; rewrite -hz (ger0_norm (sign x)) in bound.
- move=> assigned; exists (f x); split; first by [].
  by rewrite (ger0_norm (sign x)).
Qed.

Theorem menne_height_norm_of_superlevels (X Y : choiceType)
    (mu : set X -> \bar R) (nu : set Y -> \bar R)
    (f : X -> R) (g : Y -> R) (p c k : R) :
  is_measure mu -> is_measure nu -> measure_countably_measurable mu setT ->
  measure_countably_measurable nu setT ->
  meas X mu f ->
  meas Y nu g ->
  (forall x, 0 <= f x) -> (forall y, 0 <= g y) -> 1 <= p -> 0 < c -> 0 < k ->
  (forall t : R, 0 < t -> (mu [set x | (t < f x)%R] <= c%:E * nu [set y | (t < k*g y)%R])%E) ->
  (measure_lp_norm mu abs p (total_scalar_function f) <=
    (k*real_power c p^-1)%:E * measure_lp_norm nu abs p (total_scalar_function g))%E.
Proof.
move=> measure_mu measure_nu count_mu count_nu measurable_f measurable_g
  sign_f sign_g p1 c0 k0 compare.
have [a [f_int fa]] := @menne_nonnegative_height_norm_integral X mu f p measure_mu p1 measurable_f sign_f.
have [b [g_int gb]] := @menne_nonnegative_height_norm_integral Y nu g p measure_nu p1 measurable_g sign_g.
rewrite fa gb.
exact: (@menne_height_lp_of_superlevels R X Y mu nu measure_mu measure_nu count_mu count_nu f g sign_f sign_g
  (fun t _ => @total_scalar_strict_upper_measurable R X mu measure_mu f t measurable_f)
  (fun t _ => @total_scalar_strict_upper_measurable R Y nu measure_nu g t measurable_g)
  p c k a b p1 c0 k0 compare f_int g_int).
Qed.

End HeightLayerNorm.
