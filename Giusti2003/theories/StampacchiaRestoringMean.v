(** Giusti (2003), Theorem 2.14, p. 68.
    A constant vector on the integration cube has finite p-moment.
    Adding it back to the centred field gives integrability on the cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionBasic PartialNormPower MeasurableNormPower SummableRealFunctionUP
  SummableRealArithmetic VectorDaniellPairingMeasurability ExtendedRealOrderTopology
  RealPower RealPowerSumBound.
From Giusti2003 Require Import JohnNirenbergCellMeans CalderonZygmundMeanError.
From Giusti2003 Require Import StampacchiaLocalCentering.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Restore.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable A : set X.
Hypothesis hA : measure_measurable mu A.
Local Notation cut := (@giusti_jn_vector_cutoff R X W A).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_2_14_add_mean_integrable (u : X -> W) (p m b : R) (avg : W) :
  0 < p -> mu A = m%:E ->
  is_measure_measurable_function mu (partial_function_total (u : X -> T)) ->
  Int (fun x => real_power (N (cut (fun x => u x-avg) x)) p) b ->
  exists c : R, Int (fun x => real_power (N (cut u x)) p) c.
Proof.
move=> hp hM hu hU.
pose cfield := cut (fun _ => avg).
pose v := cut (fun x => u x-avg).
pose f := fun x => real_power (N (cut u x)) p.
have hC : Int (fun x => real_power (N (cfield x)) p) (real_power (N avg) p * m).
  rewrite /cfield (@giusti_2_14_power_cutoff R X W N hN A (fun _ => avg) p hp).
  exact: (@giusti_2_10_cutoff_constant_integral R X mu hMu A m (real_power (N avg) p)
    hA hM (real_power_nonnegative _ _)).
have hAdd := @real_total_integral_add R X mu hMu _ _ _ _ hU hC.
have hMaj := @real_total_integral_scale R X mu hMu _ _ (real_power 2 p) hAdd.
have hCut := @giusti_jn_vector_cutoff_measurable R X W N hN mu hMu A u hA hu.
have hPow := @measurable_norm_positive_power R X W N hN mu hMu p _ hp hCut.
have hF : is_measure_measurable_function mu (real_total_integrand f).
  apply: (@measurable_function_graph_equivalent R X (extended_real_line R) mu _ _ _ hPow)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  change ((exists w : W, cut u x = w /\ (real_power (N w) p)%:E = z) <-> (f x)%:E = z).
  split; first by move=> [w [<- hw]].
  by move=> hz; exists (cut u x).
have hDom x : `|f x| <= real_power 2 p *
    (real_power (N (v x)) p + real_power (N (cfield x)) p).
  rewrite (ger0_norm (real_power_nonnegative _ _)).
  have e : cut u x = v x+cfield x.
    rewrite /v /cfield /giusti_jn_vector_cutoff.
    by case: (pselect (A x))=> hx; rewrite ?subrK ?addr0.
  rewrite /f e.
  exact: (@norm_sum_power_bound R W N hN p (v x) (cfield x) hp).
have [a [ha _]] := @real_total_dominated_integral R X mu hMu _ _ _ hF hMaj hDom.
by exists a.
Qed.
End Restore.
