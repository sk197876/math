(** Giusti (2003), (2.25), p. 54, and Theorem 10.15, p. 368.
    On an integration cube, a bound for the quadratic mean oscillation
    bounds the mean oscillation used in the BMO endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP
  RealPower RealPowerContinuity.
From Giusti2003 Require Import PartitionOscillationPower.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CampanatoBMO.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_15_quadratic_to_mean_oscillation (u : X -> W) (m l K : R) :
  0 < m -> mu setT = m%:E -> 0 <= l -> 0 <= K ->
  is_measure_measurable_function mu (partial_function_total (u : X -> T)) ->
  Int (fun x => (N (u x))^+2) l -> l <= K^+2 * m ->
  exists b : R, 0 <= b /\ Int (fun x => N (u x)) b /\ b/m <= K.
Proof.
move=> hm hM hl hK hMeas hL hBound.
have hEq : (fun x => real_power (N (u x)) 2) = fun x => (N (u x))^+2.
  apply: funext=> x.
  exact: (@real_power_two R (N (u x)) (real_seminorm_nonnegative hN.1 (u x))).
have hI : Int (fun x => real_power (N (u x)) 2) l by rewrite hEq.
have h2 : (1:R) < 2 by rewrite ltr1n.
have hConj : ((2:R)^-1 + (2:R)^-1 = 1) by rewrite [RHS]splitr mul1r.
have [b [hb [hB hBnd]]] := @giusti_2_14_cell_lone_holder R X W N hN mu hMu
  u m 2 2 l hM h2 h2 hConj hMeas hI.
have hH : (0:R) < 2^-1 by rewrite invr_gt0 ltr0n.
have hKp : 0 <= K^+2 by rewrite exprn_ge0.
have hPow := @real_power_monotone R l _ 2^-1 hl hBound hH.
rewrite (@real_power_product R (K^+2) m 2^-1 hKp (ltW hm)) in hPow.
have hKRoot := @real_power_inverse_power R K 2^-1 hK hH.
rewrite invrK (@real_power_two R K hK) in hKRoot.
rewrite hKRoot in hPow.
have hB' := le_trans hBnd (@ler_wpM2r R _ (real_power_nonnegative m 2^-1) _ _ hPow).
have hMRoot := @real_power_inverse_power R m 2 (ltW hm) (@ltr0n R 2).
rewrite (@real_power_two R _ (real_power_nonnegative m 2^-1)) in hMRoot.
rewrite -mulrA -expr2 hMRoot in hB'.
exists b; split=> //; split=> //.
by rewrite ler_pdivrMr.
Qed.
End CampanatoBMO.
