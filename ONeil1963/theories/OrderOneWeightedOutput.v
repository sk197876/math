(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    Convert the weighted Hardy bound for the reciprocal primitive
    into the Lorentz power-integral bound for the output profile. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealPower ExtendedRealOrderTopology MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureIntegralComparison MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral MeasureAbsoluteSummability MeasurableFunctionUP MeasurableGraphEquivalence
  PartialExtendedOrderLoci PartialAbsolutePartsGraph
  SummableRealFunctionUP TotalScalarCutoff DisjointScalarCutoffSeries RealTotalCharacteristicBounds LebesgueScalarMeasure.
From ONeil1963 Require Import OrderOneReciprocalWeights PositiveReciprocalExhaustion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderOneWeightedOutput.
Variables (R : realType) (p : R) (F H : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation output := (fun t => real_power t (p/2-1) * real_power (H t) p).
Local Notation bound := (fun t => real_power t (p/2-1) * real_power (F t^-1) p).
Local Notation hardy := (fun t => real_power t (-p/2-1) * real_power (F t) p).
Local Notation integrand h := (real_total_integrand (total_scalar_cutoff P h)).

Theorem oneil_2_6_fractional_hardy_output (B : R) :
  0 < p -> (forall t, 0 < t -> 0 <= H t <= F t^-1) ->
  is_measure_integral L (integrand hardy) B%:E ->
  is_measure_measurable_function L (integrand bound) ->
  is_measure_measurable_function L (integrand output) ->
  exists v : R, is_measure_integral L (integrand output) v%:E /\ 0 <= v <= B.
Proof.
move=> p0 pointwise int_hardy measured_bound measured_output.
have actual_inverse : total_scalar_cutoff P (fun t => bound t^-1 * (t^-1)^+2) =
    total_scalar_cutoff P hardy.
  apply: funext=> t; case: (pselect (P t))=> at_t.
  - rewrite !(total_scalar_cutoff_on _ at_t) invrK.
    exact: (@oneil_2_6_fractional_output_reciprocal_weight R p t (F t) at_t).
  by rewrite !(total_scalar_cutoff_off _ at_t).
have bound0 t : P t -> 0 <= bound t.
  by move=> _; exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have equivalent := @oneil_2_6_positive_reciprocal_substitution R bound B%:E bound0 measured_bound
  (ltac:(by rewrite actual_inverse; exact: int_hardy.1)).
rewrite actual_inverse in equivalent.
have int_bound := equivalent.2 int_hardy.
have output0 t : 0 <= output t := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have cut_nonnegative := nonnegative_scalar_cutoff P output0.
have cut_bound t : total_scalar_cutoff P output t <= total_scalar_cutoff P bound t.
  case: (pselect (P t))=> at_t; last by rewrite !(total_scalar_cutoff_off _ at_t).
  rewrite !(total_scalar_cutoff_on _ at_t).
  have [Ht0 Ht_le] := andP (pointwise t at_t).
  exact (@ler_wpM2l R (real_power t (p/2-1)) (real_power_nonnegative _ _) _ _
    (@real_power_monotone R (H t) (F t^-1) p Ht0 Ht_le p0)).
have dominance : measure_almost_everywhere L (partial_extended_le_locus
    (partial_extended_function_absolute_value (integrand output)) (integrand bound)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (`|total_scalar_cutoff P output t|)%:E,(total_scalar_cutoff P bound t)%:E; split.
  - exists (total_scalar_cutoff P output t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin (ger0_norm (cut_nonnegative t)); exact: cut_bound.
have summable_bound : is_measure_summable L (integrand bound) by exists B.
have [v int_v] := (@measure_dominated_summable R R L LM _ _ measured_output summable_bound dominance).1.
exists v; split=> //.
apply/andP; split.
- have hlo := @measure_lower_integral_nonnegative R R L LM _
    (@real_total_nonnegative_almost R R L LM _ cut_nonnegative).
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) int_v.2.2) lee_fin in hlo.
rewrite -lee_fin; apply: (@measure_integral_monotone R R L LM _ _ _ _ int_v int_bound).
apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
exists (total_scalar_cutoff P output t)%:E,(total_scalar_cutoff P bound t)%:E.
by rewrite !real_total_integrand_graph lee_fin; split=> //; split.
Qed.

End OrderOneWeightedOutput.
