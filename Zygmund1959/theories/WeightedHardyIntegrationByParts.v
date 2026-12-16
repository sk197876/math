(** Zygmund (1959), volume I, Chapter I, (9.16).
    Integrate the derivative of the weighted boundary product on
    a finite positive interval using the actual primitive of f. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness MeasureIntegralBounds MeasureNonnegativeLowerIntegral
  MeasureSubsetIntegral PartialZeroExtension SummableRealFunctionUP RealTotalCharacteristicBounds ZeroExtensionNonnegative
  LebesgueScalarMeasure RealPower RealAbsoluteContinuityUP RealAbsoluteContinuityBasic RealAbsoluteContinuityAgreement
  AbsoluteContinuityFiniteVariation StieltjesSubstitution LocalRealDerivativeAgreement
  RealDerivativeRepresentative ACDerivativePrimitiveDensity.
From Zygmund1959 Require Import WeightedHardyPrimitiveDerivative WeightedHardyBoundaryDerivative
  WeightedHardyBoundaryAbsoluteContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedHardyIntegrationByParts.
Variables (R : realType) (r s : R) (f F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation C t := (`[0,t]%classic : set R).
Local Notation I t := (`]0,t]%classic : set R).
Local Notation weight t := (real_power t (s-r+1)).
Local Notation P t := (weight t*real_power (F t) r).
Local Notation H t := (weight t*real_power (Num.max 0 (F t)) r).
Local Notation dH t := ((s-r+1)*real_power t (s-r)*real_power (F t) r +
  r*weight t*real_power (F t) (r-1)*f t).

Theorem zygmund_I_9_16_finite_integration_by_parts (a b : R) :
  1 < r -> s < r-1 -> 0 < a -> a < b -> (forall t, 0 <= f t) -> F 0=0 ->
  (forall t, 0 < t -> t <= b -> is_measure_subset_integral L (I t) (real_total_integrand f) (F t)%:E) ->
  is_measure_subset_integral L (`[a,b]%classic) (real_total_integrand (fun t => dH t)) (P b-P a)%:E.
Proof.
move=> r1 s_max a0 ab f0 at_origin prefix.
have a_b := ltW ab.
have b0 := lt_trans a0 ab.
have F0 t : 0 < t -> t <= b -> 0 <= F t.
  move=> t0 tb; have actual := prefix t t0 tb.
  have positive := @real_total_nonnegative_almost R R L LM f f0.
  have restricted := @zero_extension_nonnegative_almost R R L LM (I t) (real_total_integrand f) positive.
  have estimate := @measure_lower_integral_nonnegative R R L LM _ restricted.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) actual.2.2) lee_fin in estimate.
have [ac_F differentiation] := @zygmund_I_9_16_primitive_derivative R f F b (ltW b0) at_origin prefix.
have localized := @real_absolute_continuity_restrict R F 0 a b b (ltW a0) (lexx b) ac_F.
have ac_H := @zygmund_I_9_16_boundary_product_absolutely_continuous R r s a b F r1 s_max a0 a_b localized.
pose retract := @segment_retraction R a b.
pose H0 := fun t => H (retract t).
have same t : a <= t -> t <= b -> H t=H0 t.
  by move=> a_t tb; rewrite /H0 /retract (segment_retraction_id (introT andP (conj a_t tb))).
have ac_H0 := (@real_absolute_continuity_agree R (fun t => H t) H0 a b same).1 ac_H.
have variation := @absolutely_continuous_retracted_curve_variation R (fun t => H t) a b a_b ac_H.
have total := @absolutely_continuous_derivative_primitive_density R H0 a b variation ab ac_H0
  a b (lexx a) a_b (lexx b).
have at_a : H0 a = P a by rewrite -(same a (lexx a) a_b) (max_idPr (F0 a a0 a_b)).
have at_b : H0 b = P b by rewrite -(same b a_b (lexx b)) (max_idPr (F0 b b0 (lexx b))).
rewrite at_a at_b in total.
apply: (@measure_integral_almost_equal R R L LM _ _ _ total).
pose endpoints := [set a] `|` [set b].
have null_endpoints : L endpoints=0%E := measure_null_union LM (lebesgue_scalar_singleton a) (lebesgue_scalar_singleton b).
have away : measure_almost_everywhere L (~` endpoints) by rewrite /measure_almost_everywhere setCK.
have data := measure_almost_everywhere_and LM ((measure_almost_everywhere_on_implication _ _ _).1 differentiation) away.
apply: (measure_almost_everywhere_mono LM _ data)=> t [derivative off].
case: (pselect ((`[a,b]%classic : set R) t))=> at_t.
- have [a_t tb] := andP (ltac:(by move: at_t; rewrite set_itvcc) : a <= t <= b).
  have above : a < t by rewrite lt_neqAle eq_sym a_t andbT; apply/eqP=> eq; apply: off; left.
  have below : t < b by rewrite lt_neqAle tb andbT; apply/eqP=> eq; apply: off; right.
  have t0 := lt_trans a0 above.
  have in_domain : C b t by rewrite set_itvcc; apply/andP; split; first exact: ltW.
  have actual := @zygmund_I_9_16_boundary_product_derivative R r s F t (f t) r1 t0 (F0 t t0 tb) (derivative in_domain).
  have actual_H0 := (@real_derivative_segment_interior_agreement R (fun u => H u) H0 a b t (dH t) same above below).1 actual.
  exists (dH t)%:E; split; apply/(partial_function_zero_extension_on _ _ _ at_t); apply/real_total_integrand_graph=> //.
  by rewrite (real_derivative_representative_value actual_H0).
exists 0%E; split; by apply/(partial_function_zero_extension_off _ _ _ at_t).
Qed.

End WeightedHardyIntegrationByParts.
