(** Zygmund (1959), volume I, Chapter I, (9.16).
    Derive the actual primitive and its weighted Hölder bound from
    the single input energy on the positive half-line. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import RealMetricBackground RealNormUP NormMetric RealPower ConjugateExponents
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension SubsetIntegralNullReplacement
  MeasurableFunctionUP MeasurableAlmostModification RestrictedFunctionMeasurability RestrictedAlmostEverywhere
  TotalScalarLpUP TotalScalarCutoff SummableRealFunctionUP RealTotalCharacteristicBounds ZeroExtensionNonnegative
  LebesgueScalarMeasure BorelRegularMeasureUP TaggedStepMeasurability.
From Zygmund1959 Require Import WeightedHardyPrimitive WeightedHardyInputRestriction WeightedHardyMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyPrefixes.
Variables (R : realType) (r s : R) (f : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation I x := (`]0,x]%classic : set R).
Local Notation C x := (`[0,x]%classic : set R).
Local Notation q := (finite_conjugate_exponent r).
Local Notation p := (1-s/(r-1)).
Local Notation A := (fun t => real_power t s*real_power (f t) r).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M mu f := (@is_measure_measurable_function R R [the topologicalType of scalar] mu (total_scalar_function f)).
Local Notation J S f v := (is_measure_subset_integral L S (real_total_integrand f) v%:E).

Theorem zygmund_I_9_16_prefix_from_weighted_input (x energy : R) :
  1 < r -> s < r-1 -> 0 < x -> (forall t, 0 <= f t) -> M L f ->
  is_measure_integral L (real_total_integrand (total_scalar_cutoff P A)) energy%:E ->
  exists u v : R, 0 <= u /\ 0 <= v /\
    J (C x) (total_scalar_cutoff P A) u /\ J (I x) f v /\
    `|v| <= real_power u r^-1*real_power (p^-1*real_power x p) q^-1.
Proof.
move=> r1 s_max x0 f0 measured_f weighted.
have measured_I : measure_measurable L (I x).
  exact: (@borel_regular_borel_measurable R (real_line_metric R) L LM
    (@lebesgue_scalar_borel_regular R) _ (@right_closed_interval_borel R 0 x)).
have positive : I x `<=` P by move=> t; rewrite set_itvoc=> /andP[].
have [u [energy_I /andP[u0 _]]] := @zygmund_I_9_16_finite_input_restriction R r s f (I x) energy
  measured_I positive weighted.
pose mu := measure_restrict L (I x).
have measured_local g : M L (total_scalar_cutoff P g) -> M mu g.
  move=> measured_cut.
  have restricted := @measurable_function_for_restricted_measure R R [the topologicalType of scalar] L LM (I x) _ measured_cut.
  apply: (@measurable_function_almost_equal R R [the topologicalType of scalar] mu
    (measure_restrict_is_measure LM (I x)) _ _ restricted).
  apply/(@restricted_almost_everywhere_iff R R L (I x) _).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _ at_t.
  exists (g t); split; last by [].
  change (total_scalar_cutoff P g t = g t).
  exact: total_scalar_cutoff_on (positive t at_t).
have measurable_u : M mu (fun t => real_power t (s/r)*f t).
  apply: measured_local.
  exact: (@zygmund_I_9_16_weighted_measurable R (s/r) f measured_f).
have measurable_v : M mu (fun t => real_power t (-(s/r))).
  apply: measured_local.
  exact: (@zygmund_I_9_16_positive_power_measurable R (-(s/r))).
have [v [input_I bound]] := @zygmund_I_9_16_primitive_bound R r s x f u
  r1 s_max x0 u0 (fun t _ => f0 t) measurable_u measurable_v energy_I.
have v0 : 0 <= v.
  have nonnegative := @real_total_nonnegative_almost R R L LM f f0.
  have restricted := @zero_extension_nonnegative_almost R R L LM (I x) _ nonnegative.
  have hlo := @measure_lower_integral_nonnegative R R L LM _ restricted.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) input_I.2.2) lee_fin in hlo.
have cut_I : J (I x) (total_scalar_cutoff P A) u.
  apply: (measure_integral_graph_equivalent _ energy_I)=> t z.
  case: (pselect (I x t))=> at_t.
  - by rewrite !partial_function_zero_extension_on // !real_total_integrand_graph (total_scalar_cutoff_on _ (positive t at_t)).
  by rewrite !partial_function_zero_extension_off.
have covers t : ~ [set (0:R)] t -> (I x t <-> C x t).
  move=> outside; have off : t != 0 by apply/eqP.
  rewrite set_itvoc set_itvcc; split=> /andP[lower upper]; apply/andP; split=> //.
  - exact: ltW lower.
  by rewrite lt_neqAle eq_sym off lower.
have closed := @subset_integral_null_replacement R R L (real_total_integrand (total_scalar_cutoff P A))
  (I x) (C x) [set (0:R)] u%:E LM (lebesgue_scalar_singleton 0) covers cut_I.
exists u,v; by split=> //; split=> //; split.
Qed.

End WeightedHardyPrefixes.
