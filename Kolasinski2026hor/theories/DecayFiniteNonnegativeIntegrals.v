(** Kolasiński, Lemma 9.17, eq:dg:on-X and eq:dg:sheets.
    Bounded measurable square fields have finite integrals
    for the restricted base and varifold measures. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureNonnegativeIntegral MeasureIntegralBounds MeasureIntegralUP MeasureIntegralComparison
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  RealTotalCharacteristicBounds PositiveCharacteristicMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayFiniteNonnegativeIntegrals.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).

Theorem mk2_9_17_finite_nonnegative_integral (f : X -> R) (c : R) :
  is_measure mu -> (mu setT < +oo)%E -> 0 <= c ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  (forall x, 0 <= f x) -> measure_almost_everywhere mu [set x | f x <= c] ->
  exists a : R, 0 <= a /\ is_measure_integral mu (real_total_integrand f) a%:E.
Proof.
move=> measure_mu finite_mu c0 measured f0 bound.
have [integral integral0] := @nonnegative_measurable_function_integral R X mu measure_mu _ measured
  (@real_total_nonnegative_almost R X mu measure_mu f f0).
pose a := measure_lower_integral mu (real_total_integrand f).
have constant := @nonnegative_extended_constant_integral R X mu measure_mu c%:E (ltac:(by rewrite lee_fin)).
have upper : (a <= c%:E*mu setT)%E.
  apply: (@measure_integral_monotone R X mu measure_mu _ _ _ _ integral constant).
  apply: (measure_almost_everywhere_mono measure_mu _ bound)=> x fx.
  exists (f x)%:E,c%:E; split; first by rewrite real_total_integrand_graph.
  split; first by [].
  by rewrite lee_fin.
have finite_mass : mu setT \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
have finite_a : a \is a fin_num.
  rewrite (ge0_fin_numE integral0); apply: le_lt_trans upper _.
  by rewrite -(fineK finite_mass) -EFinM ltry.
exists (fine a); split; first exact: fine_ge0 integral0.
by rewrite (fineK finite_a).
Qed.

Lemma mk2_9_17_measurable_real_superlevels (f : X -> real_line_metric R) (b : R) :
  is_measure_measurable_function mu (partial_function_total f) ->
  measure_measurable mu [set x | b < f x].
Proof.
move=> measured.
have eq : [set x | b < f x] = partial_function_preimage (partial_function_total f) [set y | b < y].
  by apply/seteqP; split=> x; [move=> hx; exists (f x)|move=> [z [<- hx]]].
by rewrite eq; exact: (measurable_function_open_preimage measured (@open_gt R b)).
Qed.

End DecayFiniteNonnegativeIntegrals.
