(** Zygmund (1959), volume I, Chapter I, (9.16).
    The actual prefix primitive is continuous on the positive ray.
    Its weighted output integrand is measurable on that ray. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra.
From Federer Require Import RealMetricBackground RealNormUP NormMetric RealPower
  RealAbsoluteContinuityBasic LebesgueScalarMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableRealEmbedding
  SummableRealFunctionUP TotalScalarLpUP TotalScalarMeasurability TotalScalarCutoff.
From Zygmund1959 Require Import WeightedHardyPrimitiveDerivative WeightedHardyMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyPrimitiveMeasurable.
Variables (R : realType) (f F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation I x := (`]0,x]%classic : set R).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (@is_measure_measurable_function R R [the topologicalType of scalar] L (total_scalar_function f)).

Hypothesis origin : F 0 = 0.
Hypothesis primitive : forall t, 0 < t -> is_measure_subset_integral L (I t)
  (real_total_integrand f) (F t)%:E.

Lemma zygmund_I_9_16_positive_primitive_continuous (t : R) :
  0 < t -> (fun u : real_line_metric R => (F u : real_line_metric R)) @ (t : real_line_metric R) -->
    (F t : real_line_metric R).
Proof.
move=> t0 U near.
have [eps eps0 inside] := (metricType_numDomainType.nbhs_mdistP (F t : real_line_metric R) U).1 near.
pose b := t+1.
have b0 : 0 <= b by apply: addr_ge0 (ltW t0) ler01.
have [ac _] := @zygmund_I_9_16_primitive_derivative R f F b b0 origin (fun u u0 _ => @primitive u u0).
have eps_half : 0 < eps/2 by rewrite divr_gt0 ?ltr0n.
have [d [d0 control]] := @real_absolute_continuity_increment_control R F 0 b ac (eps/2) eps_half.
pose radius := Num.min (Num.min t 1) d.
have radius0 : 0 < radius by rewrite /radius !lt_min t0 ltr01 d0.
apply: (metricType_numDomainType.nbhs_mdistP (t : real_line_metric R) _).2.
exists radius; first exact radius0.
move=> u near_u; apply: inside.
change (is_true (`|t-u| < radius)) in near_u.
move: near_u; rewrite /radius !lt_min=> /andP[/andP[lower upper] within].
have u0 : 0 <= u.
  have compare := le_lt_trans (ler_norm (t-u)) lower.
  lra.
have ub : u <= b.
  have compare := le_lt_trans (ler_norm (u-t)) (ltac:(by rewrite distrC) : `|u-t| < 1).
  rewrite /b; lra.
have tb : t <= b by rewrite /b lerDl ler01.
have size : `|u-t| <= d by rewrite distrC; exact: ltW within.
have estimate := control t u (ltW t0) tb u0 ub size.
change (is_true (`|F t-F u| < eps)); rewrite distrC.
apply: le_lt_trans estimate _.
by rewrite ltr_pdivrMr ?ltr0n //; lra.
Qed.

Lemma zygmund_I_9_16_positive_primitive_output_measurable (r s : R) :
  0 < r -> (forall t, 0 < t -> 0 <= F t) ->
  M (total_scalar_cutoff P (fun t => real_power t (s-r)*real_power (F t) r)).
Proof.
move=> r0 F0.
have measured_F := @zygmund_I_9_16_positive_cutoff_measurable R F zygmund_I_9_16_positive_primitive_continuous.
have cut_nonnegative t : 0 <= total_scalar_cutoff P F t.
  case: (pselect (P t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
  by rewrite (total_scalar_cutoff_on _ at_t); exact: F0.
have measured_power := @zygmund_I_9_16_nonnegative_power_measurable R r _ r0 cut_nonnegative measured_F.
have measured_D := @zygmund_I_9_16_weighted_measurable R (s-r) _ measured_power.
have same : total_scalar_cutoff P (fun t => real_power t (s-r)*real_power (total_scalar_cutoff P F t) r) =
    total_scalar_cutoff P (fun t => real_power t (s-r)*real_power (F t) r).
  apply: funext=> t; case: (pselect (P t))=> at_t.
  - by rewrite !(total_scalar_cutoff_on _ at_t).
  by rewrite !(total_scalar_cutoff_off _ at_t).
by rewrite same in measured_D.
Qed.

End WeightedHardyPrimitiveMeasurable.
