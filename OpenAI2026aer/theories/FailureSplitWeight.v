(** OpenAI (2026), Lemma 7.2. Comparing the height measure on the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureFiniteCharacteristicIntegral
  PartialExtendedOrderLoci RealMetricBackground CharacteristicFunctionUP
  CharacteristicFunctionSealed FiniteCoverMeasureBounds FiniteSetEnumerationSplit
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureDensity MeasureSubsetIntegral MeasureUpperIntegralMonotone
  PartialZeroExtension PartialFunctionBasic SummableRealFunctionUP
  RealTotalCharacteristicBounds RestrictedIntegralIdentity MeasureRestriction
  RadonMeasureUP RadonSupport MeasureSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitWeight.
Variables (R : realType) (X : topologicalType) (mu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (rad : is_radon_measure mu).
Local Notation wt f := (measure_with_density mu (real_total_integrand f)).
Local Notation line := (real_line_metric R).

(** Source for [aer_failure_split_integral]: blueprint ce:failed.
    Identify a weighted mass with the integral on a
    measurable restriction. *)
Lemma aer_failure_split_integral A (f : X -> R) b :
    measure_measurable mu A ->
    is_measure_integral (measure_restrict mu A) (real_total_integrand f) b ->
    wt f A = b.
Proof.
move=> ma hi.
have ext := (@restricted_integral_zero_extension_iff R X mu mm A _ b ma).1 hi.
rewrite (measure_with_density_laws _ _ _).
exact (measure_upper_integral_unique (measure_upper_integral_specification _ _) ext.2.1).
Qed.

(** Source for [aer_failure_split_minor]: blueprint ce:failed.
    The two measured sets may be given by different
    projections. Compare the functions only on the support. *)
Lemma aer_failure_split_minor (A B : set X) (f g : X -> R) :
    (forall x, 0 <= g x) ->
    (forall x, measure_support mu x -> A x -> B x /\ f x <= g x) ->
    (wt f A <= wt g B)%E.
Proof.
move=> pos high; rewrite !(measure_with_density_laws _ _ _).
apply: (measure_upper_integral_monotone mm).
apply: (measure_almost_everywhere_mono mm _ (radon_support_complement_null mm rad))=> x sx.
case: (pselect (A x))=> ax.
- have [bx le] := high x sx ax.
  exists (f x)%:E,(g x)%:E; split.
  + by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  split; first by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite lee_fin.
exists 0%E.
case: (pselect (B x))=> bx.
- exists (g x)%:E; split; first by rewrite partial_function_zero_extension_off.
  split; first by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite lee_fin; exact: pos.
by exists 0%E; rewrite !partial_function_zero_extension_off.
Qed.

(** Source for [aer_failure_split_upper]: blueprint ce:failed.
    A measurable ambient ball bounds the mass of the
    inverse image of a cell. *)
Lemma aer_failure_split_upper (A B : set X) (f : X -> R) c :
    measure_measurable mu B -> 0 < c ->
    (forall x, measure_support mu x -> A x -> B x /\ f x <= c) ->
    (wt f A <= c%:E * mu B)%E.
Proof.
move=> mb cp high.
have hi := @measure_positive_characteristic_integral R X mu mm B
  (@CharacteristicFunction.value R X B : X -> line) c
  (@CharacteristicFunction.laws R X B) mb cp.
have eqn := measure_upper_integral_unique (measure_upper_integral_specification _ _) hi.2.1.
rewrite (measure_with_density_laws _ _ _) -eqn.
apply: (measure_upper_integral_monotone mm).
apply: (measure_almost_everywhere_mono mm _ (radon_support_complement_null mm rad))=> x sx.
pose u := @CharacteristicFunction.value R X B.
have law := @CharacteristicFunction.laws R X B.
case: (pselect (A x))=> ax.
- have [bx le] := high x sx ax.
  exists (f x)%:E,(c*u x)%:E; split.
  + by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  split; first by exists (c*u x).
  by rewrite lee_fin /u (characteristic_on_set law bx) mulr1.
exists 0%E,(c*u x)%:E; split; first by rewrite partial_function_zero_extension_off.
split; first by exists (c*u x).
rewrite /u lee_fin; case: (pselect (B x))=> bx.
- by rewrite (characteristic_on_set law bx) mulr1; exact (ltW cp).
by rewrite (characteristic_off_set law bx) mulr0.
Qed.
End FailureSplitWeight.
