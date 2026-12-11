(** Giusti (2003), Theorem 2.14, pp. 67–68. Restoring the mean adds
    the norm of the constant field to the centred bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  MeasurableFunctionUP MeasurableNormedBasic PartialFunctionBasic SummableRealFunctionUP
  MeasureLpNormTotal MeasureLpNorm ExtendedPositivePower RealPower PartialNormPower
  MeasurableNormedFunctionUP MeasurableTotalNormedArithmetic MeasureIntegralGraphEquivalence.
From Giusti2003 Require Import StampacchiaMeanNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RestoredNorm.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation Lp p u := (measure_lp_norm mu N p (partial_function_total (u : X -> T))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_2_14_restored_norm (u : X -> W) (p m c : R) (avg : W) :
  1 <= p -> 0 <= m -> mu setT = m%:E ->
  is_measurable_normed_function mu (partial_function_total (u : X -> T)) ->
  Int (fun x => real_power (N (u x-avg)) p) c ->
  (Lp p u <= (real_power c p^-1 + N avg * real_power m p^-1)%:E)%E.
Proof.
move=> hp hm hM hu hC.
pose one := fun _ : X => (avg : T).
pose v := fun x : X => (u x-avg : T).
have hOne := @measurable_normed_total_constant R X W N hN mu hMu avg.
have hNeg := @measurable_normed_total_constant R X W N hN mu hMu (-avg).
have hV := @measurable_normed_total_add R X W N hN mu hMu u _ hu hNeg.
have hT := @total_lp_norm_triangle R X W N hN mu hMu p hp v one hV hOne.
have e : (fun x : X => v x+one x) = u.
  apply: funext=> x; by rewrite /v /one subrK.
rewrite e (@giusti_2_14_constant_norm R X W N hN mu hMu m p avg hm hM hp) in hT.
have hPower : is_measure_integral mu
    (partial_norm_power N p (partial_function_total v)) c%:E.
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  change ((real_power (N (v x)) p)%:E = z <->
    exists w : W, v x = w /\ (real_power (N w) p)%:E = z).
  split=> [hz|[w [<- hz]]] //; by exists (v x).
rewrite (@measure_lp_norm_of_integral R X W N hN mu p (partial_function_total v) c%:E
  hMu hp hV.1 hPower) /extended_positive_power /= -EFinD in hT.
exact: hT.
Qed.
End RestoredNorm.
