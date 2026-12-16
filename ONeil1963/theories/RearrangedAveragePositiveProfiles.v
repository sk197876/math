(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    The decreasing average and its reciprocal profile are measurable
    on the positive ray, with their actual pointwise values there. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normed_module.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  MeasureUP MeasurableFunctionUP TotalScalarLpUP TotalScalarCutoff LebesgueScalarMeasure.
From ONeil1963 Require Import RearrangedAverage RearrangedAverageMeasurable.
From Zygmund1959 Require Import WeightedHardyMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAveragePositiveProfiles.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation A := (@oneil_1_2_rearranged_average R X mu f).
Local Notation F t := (fine (A t)).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (@is_measure_measurable_function R R [the topologicalType of scalar] L (total_scalar_function f)).

Theorem oneil_2_6_decreasing_average_positive_profiles (a : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < a -> (A a < +oo)%E ->
  M (total_scalar_cutoff P (fun t => F t)) /\
  M (total_scalar_cutoff P (fun t => F t^-1)).
Proof.
move=> measure_mu levels a0 finite_a.
have cont := @oneil_1_6_rearranged_average_continuous_positive R X mu f a measure_mu levels a0 finite_a.
split.
  exact: (@zygmund_I_9_16_positive_cutoff_measurable R (fun t => F t) cont).
apply: (@zygmund_I_9_16_positive_cutoff_measurable R (fun t => F t^-1))=> t t0.
have inv_pos : 0 < t^-1 by rewrite invr_gt0.
have nonzero : t != 0 by rewrite (gt_eqF t0).
have inv_cont := @inv_continuous R t nonzero.
have F_cont := cont t^-1 inv_pos.
move=> U includes.
exact (inv_cont _ (F_cont U includes)).
Qed.

End RearrangedAveragePositiveProfiles.
