(** Giusti (2003), Theorem 2.14, p. 67.
    Centering the output on the root cube multiplies the strong
    estimate by at most two, by the L^p triangle inequality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureLpNorm
  MeasureLpNormTotal MeasureLpPowerIntegral
  MeasureVectorIntegralUP PartialFunctionBasic PartialNormPower MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasurableNormedBasic MeasurableNormedFunctionUP MeasurableTotalNormedArithmetic
  SummableRealFunctionUP ExtendedPositivePower ExtendedRealOrderTopology
  RealPower RealPowerContinuity.
From Giusti2003 Require Import StampacchiaMeanNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Centering.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation Lp p u := (measure_lp_norm mu N p (partial_function_total (u : X -> T))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_2_14_centered_strong_bound (u : X -> W) (m p l : R) (y : W) :
  0 < m -> mu setT = m%:E -> 1 < p ->
  is_measure_vector_integral mu (partial_function_total (u : X -> T)) y ->
  Int (fun x => real_power (N (u x)) p) l ->
  let avg := m^-1 *: y in
  exists l0 : R, 0 <= l0 /\ Int (fun x => real_power (N (u x - avg)) p) l0 /\
    real_power l0 p^-1 <= 2 * real_power l p^-1.
Proof.
move=> hm hM hp hY hL avg.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hu := hY.1.2.1.
have huP : is_measure_integral mu (partial_norm_power N p (partial_function_total (u : X -> T))) l%:E.
  apply: (measure_integral_graph_equivalent _ hL)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=; split.
  - by move=> hz; exists (u x : T).
  - move=> [w [hw hz]]; change (u x=w) in hw; by rewrite hw.
have hUn := @measure_lp_norm_of_integral R X W N hN mu p _ _ hMu (ltW hp) hu.1 huP.
rewrite /extended_positive_power /= in hUn.
have hA := @measurable_normed_total_constant R X W N hN mu hMu (-avg).
have hAn := @giusti_2_14_constant_norm R X W N hN mu hMu m p (-avg) (ltW hm) hM (ltW hp).
rewrite (real_seminorm_negate hN.1) in hAn.
have hAb := @giusti_2_14_mean_norm R X W N hN mu hMu u m p l y hm hM hp hY hL.
pose w x := u x - avg.
have hw := @measurable_normed_total_add R X W N hN mu hMu (u : X -> T) (fun _ => -avg : T) hu hA.
have hT := @total_lp_norm_triangle R X W N hN mu hMu p (ltW hp) (u : X -> T) (fun _ => -avg : T) hu hA.
rewrite hUn hAn -EFinD in hT.
have hZ : (0 <= Lp p w)%E := @measure_lp_norm_nonnegative R X W N hN mu p _ hMu (ltW hp) hw.1.
have hBound : (Lp p w <= (2 * real_power l p^-1)%:E)%E.
  apply: le_trans hT _; rewrite lee_fin.
  have -> : 2 * real_power l p^-1 = real_power l p^-1 + real_power l p^-1 by ring.
  by rewrite lerD2l.
have hFinite : Lp p w \is a fin_num by rewrite ge0_fin_numE // (le_lt_trans hBound) ?ltry.
pose c := fine (Lp p w).
have hC : Lp p w = c%:E by rewrite /c fineK.
have hC0 : 0 <= c := fine_ge0 hZ.
have hI := @measure_power_integral_from_finite_lp_norm R X W N hN mu hMu p c _ (ltW hp) hw.1 hC.
exists (real_power c p); split; first exact: real_power_nonnegative.
split.
- apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite real_total_integrand_graph.
  change ((exists v : W, w x = v /\ (real_power (N v) p)%:E = z) <->
    (real_power (N (w x)) p)%:E = z).
  split.
  + by move=> [v [<- hv]].
  by move=> hz; exists (w x).
have hpInv : 0 < p^-1 by rewrite invr_gt0.
have hPC := @real_power_inverse_power R c p^-1 hC0 hpInv.
rewrite invrK in hPC.
by rewrite hPC; move: hBound; rewrite hC lee_fin.
Qed.
End Centering.
