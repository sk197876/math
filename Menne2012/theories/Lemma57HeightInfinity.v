(** Menne (2012), proof of Lemma 5.7(8), p. 35.
    Pass to the essential norms from the finite-exponent
    estimates by Federer 2.4.17. The positive exponent of
    the missing base volume tends to the reciprocal dimension. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import MeasureUP MeasureLpNorm MeasureEssentialNorm MeasurableFunctionUP
  TotalScalarLpUP MeasureExponentDomain RealNormUP NormMetric PartialFunctionBasic
  MeasureInfinityExponentContinuity ExtendedRealOrderLimit RealScalarOrderLimits RealFiniteOrderLimitSum
  ReciprocalSequenceLimits RealPower RealPowerExponentLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightInfinity.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (d : X -> R) (g : Y -> R) (a delta beta G : R).
Local Notation meas Z rho h := (@is_measure_measurable_function R Z
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  rho (total_scalar_function h)).
Local Notation Lp mu h p := (measure_lp_norm mu (fun x : R => `|x|) p (total_scalar_function h)).
Local Notation Linfty mu h := (measure_essential_norm mu (fun x : R => `|x|) (total_scalar_function h)).

Theorem menne2012_5_7_8_height_infinity_of_finite :
  is_measure mu -> is_measure nu -> 0 < a -> 0 <= delta -> 0 < beta ->
  meas X mu d -> meas Y nu g -> (Lp nu g 1 < +oo)%E -> Linfty nu g = G%:E ->
  (forall p, 1 <= p -> (Lp mu d p <= a%:E*(Lp nu g p+(real_power delta (p^-1+beta))%:E))%E) ->
  (Linfty mu d <= a%:E*(Linfty nu g+(real_power delta beta)%:E))%E.
Proof.
move=> measure_mu measure_nu a0 delta0 beta0 d_meas g_meas finite_g1 G_value finite_estimate.
have g_sign : (0 <= Lp nu g 1)%E.
  exact: (@measure_lp_norm_nonnegative R Y R^o (fun x : R => `|x|)
    (scalar_absolute_value_norm R) nu 1 (total_scalar_function g) measure_nu (lexx _) g_meas).
have g_fin : Lp nu g 1 \is a fin_num by rewrite (ge0_fin_numE g_sign).
have finite_d1 : (Lp mu d 1 < +oo)%E.
  apply: le_lt_trans (finite_estimate 1 (lexx 1)) _.
  by rewrite -(fineK g_fin) -EFinD -EFinM ltey.
pose p (j : nat) := (j.+1%:R : R).
have p1 j : 1 <= p j by rewrite ler1n.
have exponent_limit : extended_order_limit (fun j => (p j)%:E) +oo.
  split; last by move=> b; rewrite ltNge leey.
  move=> b; case: b=> [b| |]; rewrite ?ltxx //.
  - move=> _; have b0 : 0 <= Num.max b 0 by rewrite le_max lexx orbT.
    exists (Num.bound (Num.max b 0))=> j hj; rewrite lte_fin.
    have le_b : b <= Num.max b 0 by rewrite le_max lexx.
    apply: le_lt_trans le_b _.
    apply: lt_le_trans (archi_boundP b0) _.
    by rewrite /p ler_nat; exact: leq_trans hj (leqnSn j).
  - by move=> _; exists 0%N=> j _; rewrite ltNye.
have lim_d := @measure_infinity_exponent_sequence_continuity R X mu measure_mu d p p1
  d_meas finite_d1 exponent_limit.
have lim_g := @measure_infinity_exponent_sequence_continuity R Y nu measure_nu g p p1
  g_meas finite_g1 exponent_limit.
rewrite G_value in lim_g *.
have beta_limit : extended_order_limit (fun j => ((p j)^-1+beta)%:E) beta%:E.
  have limit := @real_finite_order_limit_sum R (fun j => (p j)^-1) (fun _ => beta) 0 beta
    (@reciprocal_natural_order_limit R) (real_constant_order_limit _).
  by rewrite add0r in limit.
have exponent_positive j : 0 < (p j)^-1+beta.
  by rewrite addr_gt0 ?invr_gt0 ?ltr0n.
have defect_limit := @real_power_exponent_order_limit R (fun j => (p j)^-1+beta) beta delta
  delta0 beta0 exponent_positive beta_limit.
pose D := real_power delta beta.
pose C := a*(G+D).
rewrite -EFinD -EFinM -/D -/C.
have upper e : 0 < e -> (Linfty mu d <= (C+e)%:E)%E.
  move=> e0.
  pose eta := e/(2*a).
  have eta0 : 0 < eta by rewrite /eta divr_gt0 ?mulr_gt0 ?ltr0n.
  have [Ng upper_g] := lim_g.2 (G+eta)%:E (ltac:(by rewrite lte_fin ltrDl)).
  have [Nd upper_d] := defect_limit.2 (D+eta)%:E (ltac:(by rewrite lte_fin ltrDl)).
  rewrite leNgt; apply/negP=> above.
  have [Nf lower_f] := lim_d.1 _ above.
  pose j := maxn Nf (maxn Ng Nd).
  have low_f := lower_f j (leq_maxl _ _).
  have high_g := upper_g j (leq_trans (leq_maxl _ _) (leq_maxr _ _)).
  have high_d := upper_d j (leq_trans (leq_maxr _ _) (leq_maxr _ _)).
  have cap := lee_wpmul2l (ltac:(by rewrite lee_fin ltW) : (0 <= a%:E)%E) (leeD (ltW high_g) (ltW high_d)).
  have value : a*((G+eta)+(D+eta)) = C+e.
    have two : (2*a)*eta = e by rewrite /eta mulrCA mulfV ?mulr1 ?gt_eqF ?mulr_gt0 ?ltr0n.
    rewrite /C; nra.
  move: cap; rewrite -EFinD -EFinM value=> cap.
  by move: low_f; rewrite ltNge (le_trans (finite_estimate _ (p1 j)) cap).
case ess: (Linfty mu d)=> [c| |].
- rewrite lee_fin; apply/ler_addgt0Pr=> e e0.
  by move: (upper e e0); rewrite ess lee_fin.
- by move: (upper 1 ltr01); rewrite ess leye_eq.
- exact: leNye.
Qed.

End ComparisonHeightInfinity.
