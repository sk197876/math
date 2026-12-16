(** OpenAI (2026), Corollary 2.8. Bounds for the measure
    with density on a single measurable set. See blueprint
    eq:lt:weighted-scalar. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp cardinality classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureFiniteCharacteristicIntegral
  PartialExtendedOrderLoci RealMetricBackground CharacteristicFunctionUP
  CharacteristicFunctionSealed FiniteCoverMeasureBounds FiniteSetEnumerationSplit.

From Federer Require Import MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureDensity MeasureSubsetIntegral MeasureUpperIntegralMonotone
  PartialZeroExtension PartialFunctionBasic SummableRealFunctionUP
  RealTotalCharacteristicBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedBounds.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variables (A : set X) (f : X -> R) (c : R).
Local Notation line := (real_line_metric R).
Local Notation chi := (@CharacteristicFunction.value R X A).
Local Notation law := (@CharacteristicFunction.laws R X A).
Local Notation wt := (measure_with_density mu (real_total_integrand f)).
Hypotheses (ma : measure_measurable mu A) (cp : 0 < c).

(** Source for [aer_weighted_upper]: blueprint eq:lt:weighted-scalar.
    Compare the upper integral with that of a multiple of
    the characteristic function of the ball. *)
Lemma aer_weighted_upper :
  (forall z, A z -> f z <= c) -> (wt A <= c%:E * mu A)%E.
Proof.
move=> high.
have hi := @measure_positive_characteristic_integral R X mu mm A
  (chi : X -> line) c law ma cp.
have eq := measure_upper_integral_unique (measure_upper_integral_specification _ _) hi.2.1.
rewrite (measure_with_density_laws _ _ _) -eq.
apply: (measure_upper_integral_monotone mm).
apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> z _.
case: (pselect (A z))=> az.
- exists (f z)%:E,(c*chi z)%:E; split.
  + by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  split; first by exists (c*chi z).
  by rewrite lee_fin (characteristic_on_set law az) mulr1; exact (high _ az).
exists 0%E,(c*chi z)%:E; split.
- by rewrite partial_function_zero_extension_off.
split; first by exists (c*chi z).
by rewrite (characteristic_off_set law az) mulr0.
Qed.

(** Source for [aer_weighted_lower]: blueprint eq:lt:weighted-scalar.
    Compare in the opposite direction on the enlarged ball. *)
Lemma aer_weighted_lower :
  (forall z, A z -> c <= f z) -> (c%:E * mu A <= wt A)%E.
Proof.
move=> low.
have hi := @measure_positive_characteristic_integral R X mu mm A
  (chi : X -> line) c law ma cp.
have eq := measure_upper_integral_unique (measure_upper_integral_specification _ _) hi.2.1.
rewrite (measure_with_density_laws _ _ _) -eq.
apply: (measure_upper_integral_monotone mm).
apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> z _.
case: (pselect (A z))=> az.
- exists (c*chi z)%:E,(f z)%:E; split; first by exists (c*chi z).
  split; first by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite lee_fin (characteristic_on_set law az) mulr1; exact (low _ az).
exists (c*chi z)%:E,0%E; split; first by exists (c*chi z).
split; first by rewrite partial_function_zero_extension_off.
by rewrite (characteristic_off_set law az) mulr0.
Qed.
End WeightedBounds.
