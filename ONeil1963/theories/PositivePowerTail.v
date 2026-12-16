(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    Integrate the positive power tail used to dominate the product
    of the two decreasing averages. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import RealMetricBackground RealNormUP NormMetric ExtendedRealOrderTopology
  RealPower RealPowerDivision RealPowerContinuity RealPowerRadialIntegral
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableRealEmbedding MeasurableZeroExtension
  SummableRealFunctionUP TotalScalarLpUP TotalScalarMeasurability TotalScalarCutoff
  LebesgueScalarMeasure EuclideanLebesgueBoxes BorelRegularMeasureUP CovariantMeasureOpenMeasurability.
From ONeil1963 Require Import OrderOneReciprocalWeights PositiveReciprocalTail.
From Zygmund1959 Require Import WeightedHardyMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositivePowerTail.
Variables (R : realType) (p a : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation S := [set t : R | a < t].
Local Notation I := (`]0,a^-1[%classic : set R).
Local Notation I' := (`]0,a^-1]%classic : set R).
Local Notation g := (fun t => real_power t (-p-1)).
Local Notation weight := (fun t => real_power t (p-1)).
Local Notation inverse := (fun t => g t^-1 * (t^-1)^+2).

Lemma oneil_positive_power_cutoff_integrand_measured (C : set R) (k : R) :
  measure_measurable L C -> C `<=` P ->
  is_measure_measurable_function L (real_total_integrand (total_scalar_cutoff C (fun t => real_power t k))).
Proof.
move=> measured_C sub.
have power := @zygmund_I_9_16_positive_power_measurable R k.
have embedding := measurable_total_real_embedding LM (total_scalar_real_measurable LM power).
have measured : is_measure_measurable_function L
    (real_total_integrand (total_scalar_cutoff P (fun t => real_power t k))).
  apply: (measurable_function_graph_equivalent _ embedding)=> t z.
  by rewrite real_total_integrand_graph.
have restricted := @measurable_zero_extension R R (extended_real_line R) L LM 0%E C _ measured_C measured.
apply: (measurable_function_graph_equivalent _ restricted)=> t z.
case: (pselect (C t))=> at_t.
- by rewrite (partial_function_zero_extension_on _ _ _ at_t) !real_total_integrand_graph
    (total_scalar_cutoff_on _ (sub t at_t)) (total_scalar_cutoff_on _ at_t).
rewrite (partial_function_zero_extension_off _ _ _ at_t) real_total_integrand_graph (total_scalar_cutoff_off _ at_t).
by split=> eq; exact: esym eq.
Qed.

Theorem oneil_positive_power_tail_integral :
  0 < p -> 0 < a ->
  is_measure_subset_integral L S (real_total_integrand g) (p^-1*real_power a^-1 p)%:E.
Proof.
move=> p0 a0.
have inv_a0 : 0 < a^-1 by rewrite invr_gt0.
have measured_S : measure_measurable L S.
  apply: (@borel_regular_open_measurable R (real_line_metric R) L (lebesgue_scalar_borel_regular R)).
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun t => t) a).
  by move=> t; exact: cvg_id.
have same t (at_t : P t) : inverse t = weight t.
  rewrite (@oneil_positive_reciprocal_squared_weight R t (-p-1) at_t).
  have exponent : -(-p-1)-2 = p-1 by ring.
  by rewrite exponent.
have measured_g := @oneil_positive_power_cutoff_integrand_measured S (-p-1) measured_S
  (fun t at_t => lt_trans a0 at_t).
have measured_w := @oneil_positive_power_cutoff_integrand_measured I (p-1)
  (lebesgue_scalar_open_interval_measurable _ _) (fun t => ltac:(by rewrite set_itvoo=> /andP[])).
have measured_inverse : is_measure_measurable_function L (real_total_integrand (total_scalar_cutoff I inverse)).
  apply: (measurable_function_graph_equivalent _ measured_w)=> t z.
  rewrite !real_total_integrand_graph.
  case: (pselect (I t))=> at_t.
  - have pos : P t by move: at_t; rewrite set_itvoo=> /andP[].
    by rewrite !(total_scalar_cutoff_on _ at_t) same.
  by rewrite !(total_scalar_cutoff_off _ at_t).
apply: (@oneil_2_6_positive_reciprocal_tail_prefix R g a _ a0
  (fun t _ => real_power_nonnegative t _) measured_g measured_inverse).2.
have integral := @positive_radius_power_integral R p a^-1 p0 inv_a0.
apply: (measure_integral_graph_equivalent _ integral)=> t z.
rewrite real_total_integrand_graph /positive_radius_power.
case: (pselect (I' t))=> at_t.
- have interval : 0 < t <= a^-1 by move: at_t; rewrite set_itvoc.
  have pos : P t := (andP interval).1.
  by rewrite interval (partial_function_zero_extension_on _ _ _ at_t) real_total_integrand_graph same.
have outside : ~~ (0 < t <= a^-1).
  apply/negP=> h; apply: at_t.
  by rewrite set_itvoc.
rewrite (negPf outside) (partial_function_zero_extension_off _ _ _ at_t).
by split=> eq; exact: esym eq.
Qed.

End PositivePowerTail.
