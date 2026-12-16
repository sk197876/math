(** Zygmund (1959), volume I, Chapter I, (9.16).
    On a compact positive interval the weighted output of the
    actual primitive is measurable, bounded and summable. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval lra.
From Federer Require Import RealMetricBackground RealNormUP NormMetric RealPower
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension RestrictedIntegralIdentity
  MeasurableFunctionUP RestrictedFunctionMeasurability RestrictedAlmostEverywhere
  TotalScalarLpUP TotalScalarCutoff DisjointScalarCutoffSeries SummableRealFunctionUP
  AbsoluteContinuityFiniteVariation FiniteIntervalVariationLocalization RealTotalCharacteristicBounds LebesgueScalarMeasure EuclideanLebesgueBoxes.
From Federer Require Import FiniteMeasureEssentialBoundIntegrable.
From Zygmund1959 Require Import WeightedHardyPrimitiveDerivative WeightedHardyPrimitiveMeasurable
  WeightedHardyBoundaryAbsoluteContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyOutputRestriction.
Variables (R : realType) (r s : R) (f F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation I x := (`]0,x]%classic : set R).
Local Notation C a b := (`[a,b]%classic : set R).
Local Notation D t := (real_power t (s-r)*real_power (F t) r).
Local Notation output := (fun t => D t).
Local Notation positive_output := (total_scalar_cutoff P output).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M mu f := (@is_measure_measurable_function R R [the topologicalType of scalar] mu (total_scalar_function f)).

Theorem zygmund_I_9_16_finite_output_restriction (a b : R) :
  1 < r -> s < r-1 -> 0 < a -> a <= b -> F 0 = 0 ->
  (forall t, 0 < t -> 0 <= F t) ->
  (forall t, 0 < t -> is_measure_subset_integral L (I t) (real_total_integrand f) (F t)%:E) ->
  exists v : R, 0 <= v /\ is_measure_subset_integral L (C a b) (real_total_integrand output) v%:E.
Proof.
move=> r1 s_max a0 ab F_at_origin F0 prefix.
have r0 := lt_trans ltr01 r1.
have b0 := lt_le_trans a0 ab.
have [ac _] := @zygmund_I_9_16_primitive_derivative R f F b (ltW b0) F_at_origin (fun t t0 _ => @prefix t t0).
have [B [B0 bound_F]] := @finite_interval_curve_value_bound R F 0 b (ltW b0)
  (@real_absolute_continuity_finite_variation R F 0 b (ltW b0) ac).
pose maximum := real_power a (s-r)*real_power B r.
have maximum0 : 0 <= maximum := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have D0 t : 0 <= D t := mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have bound t : C a b t -> `|D t| <= maximum.
  rewrite set_itvcc=> /andP[at_a at_b].
  have t0 := lt_le_trans a0 at_a.
  have exponent : s-r < 0 by lra.
  have w_le := @zygmund_I_9_16_negative_power_decreases R (s-r) a t exponent a0 at_a.
  have Ft_B := le_trans (ler_norm (F t)) (bound_F t (ltW t0) at_b).
  rewrite (ger0_norm (D0 t)).
  exact: ler_pM (real_power_nonnegative _ _) (real_power_nonnegative _ _) w_le
    (@real_power_monotone R (F t) B r (@F0 t t0) Ft_B r0).
pose mu := measure_restrict L (C a b).
have measure_mu := measure_restrict_is_measure LM (C a b).
have mass : (mu setT < +oo)%E by rewrite /mu /measure_restrict setIT lebesgue_scalar_segment // ltry.
have measured := @zygmund_I_9_16_positive_primitive_output_measurable R f F F_at_origin prefix r s r0 F0.
have restricted := @measurable_function_for_restricted_measure R R [the topologicalType of scalar] L LM (C a b) _ measured.
have almost_bound : measure_almost_everywhere mu [set t | `|positive_output t| <= maximum].
  apply/(@restricted_almost_everywhere_iff R R L (C a b) _).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _ Ct.
  have Pt : P t by move: Ct; rewrite set_itvcc=> /andP[at_a _]; exact: lt_le_trans a0 at_a.
  change (is_true (`|positive_output t| <= maximum)).
  by rewrite (total_scalar_cutoff_on _ Pt); exact: bound t Ct.
have [v integral_v] := @finite_measure_essentially_bounded_summable R R mu positive_output maximum
  measure_mu mass maximum0 restricted almost_bound.
have nonnegative := @real_total_nonnegative_almost R R mu measure_mu _ (nonnegative_scalar_cutoff P D0).
have hlo := @measure_lower_integral_nonnegative R R mu measure_mu _ nonnegative.
have v0 : 0 <= v.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) integral_v.2.2) lee_fin in hlo.
exists v; split; first exact v0.
have cut := (@restricted_integral_zero_extension_iff R R L LM (C a b) _ _ (lebesgue_scalar_segment_measurable a b)).1 integral_v.
apply: (measure_integral_graph_equivalent _ cut)=> t z.
case: (pselect (C a b t))=> at_t.
- have Pt : P t by move: at_t; rewrite set_itvcc=> /andP[at_a _]; exact: lt_le_trans a0 at_a.
  by rewrite !partial_function_zero_extension_on // !real_total_integrand_graph (total_scalar_cutoff_on _ Pt).
by rewrite !partial_function_zero_extension_off.
Qed.

End WeightedHardyOutputRestriction.
