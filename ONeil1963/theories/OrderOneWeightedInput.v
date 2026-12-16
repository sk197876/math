(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    In the order-one case with principal output exponent two,
    the inverse kernel profile satisfies the weighted Hardy
    input estimate after the reciprocal substitution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealPower ExtendedRealOrderTopology MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureIntegralComparison MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral MeasureAbsoluteSummability MeasurableFunctionUP MeasurableGraphEquivalence
  PartialExtendedOrderLoci PartialAbsolutePartsGraph
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff DisjointScalarCutoffSeries RealTotalCharacteristicBounds
  LebesgueScalarMeasure.
From ONeil1963 Require Import OrderOneLorentzWeights OrderOneReciprocalWeights PositiveReciprocalExhaustion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderOneWeightedInput.
Variables (R : realType) (p alpha K : R) (F G : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation psi t := ((t^-1)^+2 * (F t^-1 * G t^-1)).
Local Notation inverse_input := (fun t => real_power t (p/2-1) * real_power (psi t) p).
Local Notation input := (fun t => real_power t (3 * p/2-1) * real_power (F t * G t) p).
Local Notation f_power := (fun t => real_power (F t) p).
Local Notation integrand h := (real_total_integrand (total_scalar_cutoff P h)).

Theorem oneil_2_6_fractional_hardy_input (A : R) :
  0 < p -> p^-1 = 1/2+alpha -> 0 <= K ->
  (forall t, 0 < t -> 0 <= F t) -> (forall t, 0 < t -> 0 <= G t) ->
  (forall t, 0 < t -> G t <= K*real_power t (alpha-1)) ->
  is_measure_integral L (integrand f_power) A%:E ->
  is_measure_measurable_function L (integrand input) ->
  is_measure_measurable_function L (integrand inverse_input) ->
  exists v : R, is_measure_integral L (integrand inverse_input) v%:E /\
    0 <= v /\ v <= real_power K p*A.
Proof.
move=> p0 exponent K0 F0 G0 kernel energy measured measured_inverse.
have point_bound t (pos : P t) : input t <= real_power K p * f_power t.
  exact: (@oneil_2_6_fractional_weighted_kernel_bound R p alpha t (F t) (G t) K
    p0 exponent pos (F0 t pos) (G0 t pos) K0 (kernel t pos)).
have input0 t : 0 <= input t := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have cut_nonnegative := nonnegative_scalar_cutoff P input0.
pose majorant := fun t => real_power K p * total_scalar_cutoff P f_power t.
have int_majorant := @real_total_integral_scale R R L LM _ _ (real_power K p) energy.
have cut_bound t : total_scalar_cutoff P input t <= majorant t.
  case: (pselect (P t))=> at_t.
  - by rewrite /majorant !(total_scalar_cutoff_on _ at_t); exact: point_bound.
  by rewrite /majorant !(total_scalar_cutoff_off _ at_t) mulr0.
have dominance : measure_almost_everywhere L (partial_extended_le_locus
    (partial_extended_function_absolute_value (integrand input)) (real_total_integrand majorant)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (`|total_scalar_cutoff P input t|)%:E,(majorant t)%:E; split.
  - exists (total_scalar_cutoff P input t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin (ger0_norm (cut_nonnegative t)); exact: cut_bound.
have sum_majorant : is_measure_summable L (real_total_integrand majorant).
  by exists (real_power K p*A).
have [v int_v] := (@measure_dominated_summable R R L LM _ _ measured sum_majorant dominance).1.
have lower := @measure_lower_integral_nonnegative R R L LM _
  (@real_total_nonnegative_almost R R L LM _ cut_nonnegative).
have v0 : 0 <= v.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) int_v.2.2) lee_fin in lower.
have v_bound : v <= real_power K p*A.
  rewrite -lee_fin; apply: (@measure_integral_monotone R R L LM _ _ _ _ int_v int_majorant).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (total_scalar_cutoff P input t)%:E,(majorant t)%:E.
  by rewrite !real_total_integrand_graph lee_fin; split=> //; split.
have reciprocal : total_scalar_cutoff P (fun t => inverse_input t^-1 * (t^-1)^+2) =
    total_scalar_cutoff P input.
  apply: funext=> t; case: (pselect (P t))=> at_t.
  - rewrite !(total_scalar_cutoff_on _ at_t).
    have v_nonnegative := mulr_ge0 (F0 t at_t) (G0 t at_t).
    rewrite -(oneil_2_6_fractional_input_reciprocal_weight p at_t v_nonnegative).
    by rewrite !invrK.
  by rewrite !(total_scalar_cutoff_off _ at_t).
exists v; split; last by split.
have inverse0 t : P t -> 0 <= inverse_input t.
  by move=> _; exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have equal := @oneil_2_6_positive_reciprocal_substitution R inverse_input v%:E inverse0 measured_inverse
  (ltac:(by rewrite reciprocal)).
by rewrite reciprocal in equal; exact: equal.2 int_v.
Qed.

End OrderOneWeightedInput.
