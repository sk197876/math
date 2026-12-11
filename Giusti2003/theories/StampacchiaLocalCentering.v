(** Giusti (2003), Theorem 2.14, p. 67.
    Center the output on its integration cube and extend by zero.
    Its strong L^p bound uses the original factor two. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric VectorDaniellHypotheses MeasureUP MeasureBasic
  MeasureRestriction MeasureIntegralUP MeasureIntegralComparison MeasureVectorIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP RestrictedTotalLone
  RealTotalCharacteristicBounds RealPower.
From Giusti2003 Require Import CalderonZygmundCellMeans JohnNirenbergCellMeans
  PartitionOscillationRestriction StampacchiaCentering.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Cell.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable A : set X.
Hypothesis hA : measure_measurable mu A.
Local Notation muA := (measure_restrict mu A).
Local Notation hmA := (measure_restrict_is_measure hMu A).
Local Notation cut := (@giusti_jn_vector_cutoff R X W A).
Local Notation C := (@giusti_calderon_zygmund_cutoff R X).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma giusti_2_14_power_cutoff (u : X -> W) p :
  0 < p -> (fun x => real_power (N (cut u x)) p) = C (fun x => real_power (N (u x)) p) A.
Proof.
move=> hp; apply: funext=> x.
rewrite /giusti_jn_vector_cutoff /giusti_calderon_zygmund_cutoff.
case: (pselect (A x))=> // hX.
by rewrite (real_seminorm_zero hN.1) real_power_zero_base ?lt0r_neq0.
Qed.

Theorem giusti_2_14_local_centered_strong_bound (u : X -> W) (m p l : R) (y : W) :
  0 < m -> mu A = m%:E -> 1 < p ->
  is_measure_measurable_function mu (partial_function_total (u : X -> T)) ->
  is_measure_summable mu (real_total_integrand (fun x => N (u x))) ->
  is_measure_vector_integral mu (partial_function_total (cut u : X -> T)) y ->
  Int (fun x => real_power (N (u x)) p) l ->
  let avg := m^-1 *: y in
  exists l0 : R, 0 <= l0 /\ Int (fun x => real_power (N (cut (fun x => u x - avg) x)) p) l0 /\
    real_power l0 p^-1 <= 2 * real_power l p^-1.
Proof.
move=> hm hM hp hMeas hLone hY hL avg.
have hp0 : 0 < p := lt_trans ltr01 hp.
pose g x := real_power (N (u x)) p.
have hSum : is_measure_summable mu (real_total_integrand g) by exists l.
pose lA := giusti_calderon_zygmund_integral mu g A.
have hG : Int (C g A) lA := @giusti_2_10_cutoff_integral R X mu hMu g hSum A hA.
have hlA : 0 <= lA := @giusti_2_10_integral_nonnegative R X mu hMu g hSum
  (fun x => real_power_nonnegative _ _) A hA.
have hLe : lA <= l.
  rewrite -lee_fin; apply: (measure_integral_monotone hMu hG hL).
  apply: (@real_total_pointwise_order_almost R X mu hMu)=> x.
  case: (pselect (A x))=> hx.
  - by rewrite (@giusti_2_10_cutoff_on R X g A x hx).
  by rewrite (@giusti_2_10_cutoff_off R X g A x hx); exact: real_power_nonnegative.
have eCut := @giusti_2_14_cell_scalar_cutoff R X A g.
rewrite eCut in hG.
have hLocal := (restricted_real_integral_cutoff_iff hMu g lA%:E hA).2 hG.
have hYLocal := @giusti_2_14_restricted_cell_mean R X W N hN hSep mu hMu A hA u y hMeas hLone hY.
have hMass : muA setT = m%:E by rewrite /measure_restrict setIT hM.
have [l0 [hl [hC hB]]] := @giusti_2_14_centered_strong_bound R X W N hN muA hmA u m p lA y
  hm hMass hp hYLocal hLocal.
exists l0; split=> //; split.
- rewrite (giusti_2_14_power_cutoff (fun x => u x-avg) hp0).
  rewrite (@giusti_2_14_cell_scalar_cutoff R X A (fun x => real_power (N (u x-avg)) p)).
  exact: (restricted_real_integral_cutoff_iff hMu _ l0%:E hA).1 hC.
apply: le_trans hB _.
apply: (@ler_wpM2l R 2 (@ler0n R 2)).
exact: (@real_power_monotone R lA l p^-1 hlA hLe ltac:(by rewrite invr_gt0)).
Qed.
End Cell.
