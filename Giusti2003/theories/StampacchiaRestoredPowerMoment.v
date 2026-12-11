(** Giusti (2003), section 10.4, application of Theorem 2.14.
    Express the bound after the mean is restored as a bound
    on the actual p-th power moment of the field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  MeasureLpNorm MeasureLpNormUP ExtendedPositivePower PartialNormPower RealPower
  RealPowerContinuity SummableRealFunctionUP PartialFunctionBasic
  MeasurableFunctionUP VectorDaniellHypotheses SeparableTargetNormedMeasurability
  MeasurableNormedFunctionUP MeasureIntegralGraphEquivalence RadialHolderExtensionPolar.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaRestoredPowerMoment.
Variables (R : realType) (E : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation f v := (partial_function_total (v : E -> T)).
Local Notation M v := (is_measure_measurable_function mu (f v)).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma giusti_10_63_norm_power_moment (v : E -> W) p b :
  1 <= p -> M v -> I (fun x => real_power (N (v x)) p) b ->
  0 <= b /\ measure_lp_norm mu N p (f v) = (real_power b p^-1)%:E.
Proof.
move=> hp hv hb.
have h0 := @total_integral_nonnegative R E mu _ _ hm (fun x => real_power_nonnegative _ _) hb.
rewrite lee_fin in h0.
split; first exact h0.
have [D [hD hDense]] := hSep.
have hV := @separable_target_measurable_normed R E W N hN D mu hm (f v) hD hDense hv.
have hI : is_measure_integral mu (partial_norm_power N p (f v)) b%:E.
  apply: (measure_integral_graph_equivalent _ hb)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  change ((real_power (N (v x)) p)%:E = z <->
    exists w : W, v x=w /\ (real_power (N w) p)%:E = z).
  split=> [hz|[w [<- hz]]] //; by exists (v x).
by rewrite (@measure_lp_norm_of_integral R E W N hN mu p (f v) b%:E hm hp hV.1 hI) /extended_positive_power.
Qed.

Theorem giusti_10_63_power_bound_from_norm (v : E -> W) p a b C :
  1 <= p -> 0 <= b -> 0 <= C ->
  M v -> I (fun x => real_power (N (v x)) p) a ->
  (measure_lp_norm mu N p (f v) <= (C*real_power b p^-1)%:E)%E ->
  a <= real_power C p*b.
Proof.
move=> hp hb hC hv ha hNorm.
have [ha0 eA] := giusti_10_63_norm_power_moment hp hv ha.
rewrite eA lee_fin in hNorm.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have hInv : 0 < p^-1 by rewrite invr_gt0.
have h := @real_power_monotone R _ _ p (real_power_nonnegative _ _) hNorm hp0.
rewrite real_power_product ?hC ?real_power_nonnegative // in h.
have e (d : R) (hd : 0 <= d) : real_power (real_power d p^-1) p = d.
  by rewrite real_power_positive_iterate ?mulfV ?mulVf ?gt_eqF // real_power_one_exponent.
by rewrite (e a ha0) (e b hb) in h.
Qed.
End StampacchiaRestoredPowerMoment.
