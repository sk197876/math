(** Zygmund (1959), volume I, Chapter I, (9.16).
    Measurability of the positive-ray weights, with no restriction
    on the sign of the exponent of the radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import RealMetricBackground RealNormUP NormMetric RealPower RealPowerDifferential RealPowerContinuity
  ScalarDifferentialContinuity ScalarOpenZeroBorel BorelRegularMeasureUP BorelFunctionUP CovariantMeasureOpenMeasurability
  MeasureUP MeasureAlmostBasic MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  TotalScalarLpUP TotalScalarMeasurability TotalScalarArithmetic TotalScalarCutoff LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyMeasurability.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : real_line_metric R | 0 < t].
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (@is_measure_measurable_function R R [the topologicalType of scalar] L (total_scalar_function f)).

Lemma zygmund_I_9_16_positive_cutoff_measurable (f : R -> R) :
  (forall t : R, 0 < t -> (fun x : real_line_metric R => (f x : real_line_metric R)) @ t -->
      (f t : real_line_metric R)) ->
  M (total_scalar_cutoff P f).
Proof.
move=> continuous_on.
have open_P : open P.
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun t => t) 0).
  by move=> t; exact: cvg_id.
have borel_on := @scalar_open_zero_borel R P f open_P continuous_on.
have measured : is_measure_measurable_function L
    (partial_function_total (total_scalar_cutoff P f : R -> real_line_metric R)).
  constructor.
  - by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true LM.
  move=> U open_U; rewrite partial_function_total_preimage.
  have equal : (fun x : real_line_metric R => ((if asbool (P x) then f x else 0) : real_line_metric R)) =
    (total_scalar_cutoff P f : real_line_metric R -> real_line_metric R).
    apply: funext=> t; case: (pselect (P t))=> at_t.
    - by rewrite (asboolT at_t) (total_scalar_cutoff_on _ at_t).
    by rewrite (asboolF at_t) (total_scalar_cutoff_off _ at_t).
  have preimage := borel_on U open_U.
  rewrite equal in preimage.
  exact: (borel_regular_borel_measurable LM (lebesgue_scalar_borel_regular R) preimage).
exact: (@real_total_scalar_measurable R R L LM _ measured).
Qed.

Lemma zygmund_I_9_16_positive_power_measurable (p : R) :
  M (total_scalar_cutoff P (fun t => real_power t p)).
Proof.
apply: zygmund_I_9_16_positive_cutoff_measurable=> t t0.
exact: scalar_differential_continuous_at (@real_power_differential R p t t0).
Qed.

Lemma zygmund_I_9_16_weighted_measurable (p : R) (f : R -> R) :
  M f -> M (total_scalar_cutoff P (fun t => real_power t p*f t)).
Proof.
move=> measured_f.
have prod := @measurable_total_scalar_product R R L LM _ _
  (zygmund_I_9_16_positive_power_measurable p) measured_f.
have same : (fun x => total_scalar_cutoff P (fun t => real_power t p) x * f x) =
    total_scalar_cutoff P (fun t => real_power t p*f t).
  apply: funext=> t; case: (pselect (P t))=> at_t.
  - by rewrite !(total_scalar_cutoff_on _ at_t).
  by rewrite !(total_scalar_cutoff_off _ at_t) mul0r.
by rewrite -same.
Qed.

Lemma zygmund_I_9_16_nonnegative_power_measurable (p : R) (f : R -> R) :
  0 < p -> (forall t, 0 <= f t) -> M f -> M (fun t => real_power (f t) p).
Proof.
move=> p0 f0 measured_f.
have positive_part : continuous (fun t : real_line_metric R => (Num.max 0 t : real_line_metric R)).
  change (continuous (fun t : R^o => (Num.max 0 t : R^o))).
  by move=> t; apply: continuous_max; [exact: cvg_cst|exact: cvg_id].
have power := @real_power_continuous_comp R (real_line_metric R) (fun t => Num.max 0 t) p
  positive_part (fun t => ltac:(by rewrite le_max lexx)) p0.
have measured := @total_scalar_continuous_operation R R L LM f (fun t => real_power (Num.max 0 t) p) power measured_f.
have same : (fun t => real_power (Num.max 0 (f t)) p) = (fun t => real_power (f t) p).
  by apply: funext=> t; rewrite (max_idPr (f0 t)).
by rewrite same in measured.
Qed.

End WeightedHardyMeasurability.
