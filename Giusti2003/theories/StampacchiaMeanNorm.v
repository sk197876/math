(** Giusti (2003), Theorem 2.14, pp. 67–68.
    Hölder's inequality bounds the constant mean by the original
    field in the same L^p norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureLpNorm
  MeasureVectorIntegralUP MeasureVectorIntegralBound PartialFunctionBasic
  PartialNormPower MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableNormedBasic TotalVectorIntegralDomination
  SummableRealFunctionUP FiniteMeasureBoundedNorm ExtendedPositivePower
  RealPower RealPowerContinuity RealPowerSuccessor ConjugateExponents.
From Giusti2003 Require Import PartitionOscillationPower.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanNorm.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation Lp p u := (measure_lp_norm mu N p (partial_function_total (u : X -> T))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma giusti_2_14_constant_norm (m p : R) (c : W) :
  0 <= m -> mu setT = m%:E -> 1 <= p ->
  Lp p (fun _ => c) = (N c * real_power m p^-1)%:E.
Proof.
move=> hm hM hp.
have hC := @finite_measure_constant_integral R X mu hMu m (real_power (N c) p) hM.
pose cfield := partial_function_total (fun _ : X => (c : T)).
have hPower : is_measure_integral mu (partial_norm_power N p cfield)
    (real_power (N c) p * m)%:E.
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  change ((real_power (N c) p)%:E = z <->
    exists w : W, c = w /\ (real_power (N w) p)%:E = z).
  split; first by move=> hz; exists c.
  by move=> [w [<- hz]].
have hMeas := (@measurable_normed_total_constant R X W N hN mu hMu c).1.
rewrite (@measure_lp_norm_of_integral R X W N hN mu p cfield _ hMu hp hMeas hPower)
  /extended_positive_power /= real_power_product ?real_power_nonnegative //.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have hInv : 0 < p^-1 by rewrite invr_gt0.
have hPC := @real_power_inverse_power R (N c) p^-1 (real_seminorm_nonnegative hN.1 c) hInv.
rewrite invrK in hPC.
by rewrite hPC.
Qed.

Theorem giusti_2_14_mean_norm (u : X -> W) (m p l : R) (y : W) :
  0 < m -> mu setT = m%:E -> 1 < p ->
  is_measure_vector_integral mu (partial_function_total (u : X -> T)) y ->
  Int (fun x => real_power (N (u x)) p) l ->
  N (m^-1 *: y) * real_power m p^-1 <= real_power l p^-1.
Proof.
move=> hm hMass hp hY hL.
pose q := finite_conjugate_exponent p.
have hq := finite_conjugate_exponent_strict hp.
have hpq := finite_conjugate_exponent_reciprocals hp.
have [b [_ [hb hBound]]] := @giusti_2_14_cell_lone_holder R X W N hN mu hMu
  u m p q l hMass hp hq hpq hY.1.2.1.1 hL.
have hNorm := @total_vector_lone_norm_value R X W N hN mu hMu u b hY.1.2.1.1 hb.
have hYB := @measure_vector_integral_norm_bound R X W N hN mu hMu _ y hY.
rewrite hNorm lee_fin in hYB.
have hInv : 0 <= m^-1 by rewrite invr_ge0 ltW.
rewrite (real_seminorm_scale hN.1) (ger0_norm hInv) -mulrA.
apply: le_trans (@ler_wpM2l R m^-1 hInv _ _
  (@ler_wpM2r R (real_power m p^-1) (real_power_nonnegative _ _) _ _ (le_trans hYB hBound))) _.
rewrite -mulrA -real_power_add_exponents_positive // [q^-1 + p^-1]addrC hpq
  (real_power_one_exponent (ltW hm)).
by rewrite [real_power l p^-1 * m]mulrC mulrA mulVf ?mul1r ?lt0r_neq0.
Qed.
End MeanNorm.
