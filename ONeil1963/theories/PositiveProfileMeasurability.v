(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    Measurability of the products and powers in the reciprocal
    change of variables, with arbitrary measurable positive cutoffs. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normed_module.
From Federer Require Import RealMetricBackground RealNormUP NormMetric ExtendedRealOrderTopology
  RealPower RealPowerContinuity MeasureUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableRealEmbedding MeasurableZeroExtension PartialZeroExtension
  SummableRealFunctionUP TotalScalarLpUP TotalScalarMeasurability TotalScalarCutoff
  LebesgueScalarMeasure.
From Zygmund1959 Require Import WeightedHardyMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositiveProfileMeasurability.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation C f t :=
  ((f : real_line_metric R -> real_line_metric R) @ (t : real_line_metric R) --> f t).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (@is_measure_measurable_function R R [the topologicalType of scalar] L
  (total_scalar_function f)).

Lemma oneil_2_6_positive_profile_reciprocal_continuous (f : R -> R) :
  (forall t, 0 < t -> C f t) -> forall t, 0 < t -> C (fun u => f u^-1) t.
Proof.
move=> cont t t0 U near.
have inv_pos : 0 < t^-1 by rewrite invr_gt0.
have nonzero : t != 0 by rewrite (gt_eqF t0).
exact: (@inv_continuous R t nonzero _ (cont t^-1 inv_pos U near)).
Qed.

Lemma oneil_2_6_positive_profile_weighted_power_measurable (f : R -> R) (k p : R) :
  0 < p -> (forall t, 0 < t -> 0 <= f t) -> (forall t, 0 < t -> C f t) ->
  M (total_scalar_cutoff P (fun t => real_power t k * real_power (f t) p)).
Proof.
move=> p0 f0 cont.
have measured := @zygmund_I_9_16_positive_cutoff_measurable R f cont.
have cut0 t : 0 <= total_scalar_cutoff P f t.
  case: (pselect (P t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
  by rewrite (total_scalar_cutoff_on _ at_t); exact: f0.
have measured_power := @zygmund_I_9_16_nonnegative_power_measurable R p _ p0 cut0 measured.
have measured_weighted := @zygmund_I_9_16_weighted_measurable R k _ measured_power.
have same : total_scalar_cutoff P (fun t =>
    real_power t k * real_power (total_scalar_cutoff P f t) p) =
  total_scalar_cutoff P (fun t => real_power t k * real_power (f t) p).
  apply: funext=> t; case: (pselect (P t))=> t0.
  - by rewrite !(total_scalar_cutoff_on _ t0).
  by rewrite !(total_scalar_cutoff_off _ t0).
by rewrite same in measured_weighted.
Qed.

Lemma oneil_2_6_positive_profile_measurable_integrand (S : set R) (f : R -> R) :
  measure_measurable L S -> S `<=` P -> M (total_scalar_cutoff P f) ->
  is_measure_measurable_function L (real_total_integrand (total_scalar_cutoff S f)).
Proof.
move=> measured_S sub measured_f.
have embedding := measurable_total_real_embedding LM (total_scalar_real_measurable LM measured_f).
have measured : is_measure_measurable_function L (real_total_integrand (total_scalar_cutoff P f)).
  apply: (measurable_function_graph_equivalent _ embedding)=> t z.
  by rewrite real_total_integrand_graph.
have restricted := @measurable_zero_extension R R (extended_real_line R) L LM 0%E S _ measured_S measured.
apply: (measurable_function_graph_equivalent _ restricted)=> t z.
case: (pselect (S t))=> at_t.
- by rewrite (partial_function_zero_extension_on _ _ _ at_t) !real_total_integrand_graph
    (total_scalar_cutoff_on _ (sub t at_t)) (total_scalar_cutoff_on _ at_t).
rewrite (partial_function_zero_extension_off _ _ _ at_t) real_total_integrand_graph (total_scalar_cutoff_off _ at_t).
by split=> eq; exact: esym eq.
Qed.

End PositiveProfileMeasurability.
