(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Apply the interior approximation on smaller concentric balls
    and exhaust the full ball. The estimate passes to the limit
    by Federer's lower semicontinuity of the Lebesgue norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureRestriction MeasureLpNorm
  MeasureRealLpMembership MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionLimitUP
  TotalScalarLpUP TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm
  TotalScalarLpLowerSemicontinuity TotalScalarCutoff
  ExtendedLowerLimit ExtendedLowerLimitUP ExtendedLowerLimitUpperBound.
From GT2001 Require Import MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorLpExhaustion.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L v := (total_scalar_lp v p%:E).
Local Notation N v := (finite_total_scalar_lp_norm v p%:E).
Local Notation Nbar f := (total_scalar_lp_norm mu p%:E f).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (@is_measure_measurable_function R X ST mu (total_scalar_function f)).
Local Notation muS S := (measure_restrict mu S).

Theorem menne_3_4_lp_exhaustion (A : nat -> set X) (f : X -> R) C :
  1 <= p -> (forall n, measure_measurable mu (A n)) -> M f ->
  measure_almost_everywhere mu [set x | exists N0, forall n, (N0 <= n)%N -> A n x] ->
  (forall n, L (muS (A n)) f) ->
  (forall e, 0 < e -> exists K, forall n, (K <= n)%N -> N (muS (A n)) f <= C+e) ->
  L mu f /\ N mu f <= C.
Proof.
move=> hp hA hf hCover hL hN.
pose z n := @total_scalar_cutoff R X (A n) f.
have hCut n : L mu (z n) /\ N mu (z n) = N (muS (A n)) f.
  exact: (@gt_7_2_zero_extension_lp_isometry R X mu hm p hp (A n) (hA n) f (hL n)).
have hM n := (hCut n).1.2.1.
have hLim : measure_almost_everywhere mu
    (partial_function_limit_locus (fun n => total_scalar_function (z n)) (total_scalar_function f)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hCover)=> x [K hK].
  exists (fun n => z n x), (f x); split; first by [].
  split; first by [].
  have heq : \forall n \near \oo, z n x=f x.
    exists K=> // n hn.
    by rewrite /z total_scalar_cutoff_on //; exact: hK.
  exact: cvg_near_cst _ heq.
have hpE : (1 <= p%:E)%E := hp.
have hF := @total_scalar_lp_norm_lower_semicontinuous R X mu hm p%:E z f hpE hM hf hLim.
have hUpper e : 0 < e -> (Nbar f <= (C+e)%:E)%E.
  move=> he; apply: le_trans hF _.
  apply: extended_lower_limit_eventual_upper_bound (extended_lower_limit_laws _) _.
  have [K hK] := hN e he.
  exists K=> n hn.
  rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm p%:E _ (hCut n).1)
    (hCut n).2 lee_fin.
  exact: hK.
have hFin : Nbar f \is a fin_num.
  rewrite ge0_fin_numE; last exact: (@total_scalar_lp_norm_nonnegative R X mu hm p%:E f hpE hf).
  exact: le_lt_trans (hUpper 1 ltr01) (ltry _).
have eF := esym (fineK hFin).
have hLf : L mu f.
  apply: (@total_scalar_lp_finite_equivalence R X mu hm p f).2.
  exact: (@measurable_real_finite_norm_lp R X mu hm p _ (total_scalar_function f) hp hf eF).
split; first exact hLf.
apply/ler_addgt0Pr=> e he.
have h := hUpper e he.
by rewrite eF lee_fin in h.
Qed.
End InteriorLpExhaustion.
