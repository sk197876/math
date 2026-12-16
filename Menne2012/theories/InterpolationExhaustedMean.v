(** Menne (2012), proof of Lemma 6.1. The integral over a
    positive-measure averaging subset is stable when a
    measurable part of small volume is removed. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity NestedSubsetIntegralDifference NonnegativeSubsetIntegralContinuity
  MeasureIntegralAbsolute MeasureIntegralGraphEquivalence MeasureIntegralUniqueness PartialFunctionUP
  SummableRealFunctionUP TotalScalarLpUP TotalLoneSummability TotalScalarPairing PartialZeroExtension
  ExtendedRealOrderTopology.
From GT2001 Require Import MollificationLpRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationExhaustedMean.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (u : X -> R) (A : set X).
Local Notation nu := (measure_restrict mu A).
Local Notation I B x := (is_measure_subset_integral mu B (real_total_integrand u) x%:E).
Variables (v a : R).

Theorem menne_6_1_mean_on_large_subset :
  is_measure mu -> measure_measurable mu A -> 0 < v -> mu A=v%:E ->
  total_scalar_lp nu (1:R)%:E u -> I A a ->
  forall e, 0 < e -> exists delta, 0 < delta /\
    forall B : set X, measure_measurable mu B -> B `<=` A -> (mu (A `\` B) <= delta%:E)%E ->
      exists w b : R, 0 < w /\ v/2 <= w /\ mu B=w%:E /\ I B b /\ `|b/w-a/v| < e.
Proof.
move=> measure_mu measured_A v0 volume Lu integral_A e e0.
have measure_nu := measure_restrict_is_measure measure_mu A.
have I_abs := @total_scalar_lone_absolute_integral R X nu measure_nu u Lu.
have I_abs_A := (@restricted_integral_zero_extension_iff R X mu measure_mu A _ _ measured_A).1 I_abs.
have threshold0 : 0 < e*v/4 by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
have nonnegative x z : partial_function_graph (real_total_integrand (fun y : X => `|u y|)) x z -> (0 <= z)%E.
  by rewrite real_total_integrand_graph=> <-; rewrite lee_fin normr_ge0.
have [d [d0 tail_bound]] := @nonnegative_subset_integral_small_sets R X mu _ A _ _
  measure_mu nonnegative I_abs_A threshold0.
pose q := e*v^+2/(4*(`|a|+1)).
have a1 : 0 < `|a|+1.
  have h : (1:R) <= `|a|+1 by rewrite addrC lerDl normr_ge0.
  exact: lt_le_trans ltr01 h.
have denom0 : 0 < 4*(`|a|+1) by rewrite mulr_gt0 ?ltr0n.
have q0 : 0 < q by rewrite /q divr_gt0 ?mulr_gt0 ?exprn_gt0.
have vhalf0 : 0 < v/2 by rewrite divr_gt0 ?ltr0n.
pose delta := Num.min d (Num.min (v/2) q).
exists delta; split; first by rewrite /delta !lt_min d0 vhalf0 q0.
move=> B measured_B BA close.
have d_cap : delta <= d by rewrite /delta ge_min lexx.
have half_cap : delta <= v/2 by rewrite /delta !ge_min lexx orbT.
have q_cap : delta <= q by rewrite /delta !ge_min lexx !orbT.
have sub_cap := @measure_mono R X mu measure_mu _ _ BA.
have finite : mu B \is a fin_num.
  rewrite ge0_fin_numE ?measure_nonnegative //.
  by apply: le_lt_trans sub_cap _; rewrite volume ltry.
pose w := fine (mu B).
have B_volume : mu B=w%:E := esym (fineK finite).
have partition : (mu A = mu B+mu (A `\` B))%E.
  have equal : B `&` A = B by apply/seteqP; split=> x; [by move=> []|move=> Bx; split=> //; exact: BA].
  have h := measured_B A.
  by rewrite (setIC A B) equal in h.
have loss : v-w <= delta.
  have h := leeD (lexx (mu B)) close.
  rewrite -partition volume B_volume -EFinD lee_fin in h.
  by rewrite lerBlDl.
have v_w : v/2 <= w.
  have h := le_trans loss half_cap.
  have equal : v-v/2 = v/2 by field.
  by move: h; rewrite lerBlDr -lerBlDl equal.
have w0 := lt_le_trans vhalf0 v_w.
have B_measured : measure_measurable nu B := measure_restrict_measurable A measured_B.
have restriction : measure_restrict nu B = measure_restrict mu B.
  apply: funext=> S; rewrite /measure_restrict setIA.
  have -> : A `&` B = B by apply/seteqP; split=> x; [by move=> []|move=> Bx; split=> //; exact: BA].
  by [].
have [Lu_B _] := @gt_7_2_restriction_lp_bound R X nu measure_nu 1 (lexx 1) B B_measured u Lu.
rewrite restriction in Lu_B.
have [b ib] := @total_lone_summable_real R X (measure_restrict mu B) (measure_restrict_is_measure measure_mu B) u Lu_B.
have I_B := (@restricted_integral_zero_extension_iff R X mu measure_mu B _ _ measured_B).1 ib.
exists w,b; split=> //; split=> //; split=> //; split=> //.
pose E := A `\` B.
have E_measured := measure_measurable_difference measure_mu measured_A measured_B.
have E_cap : (mu E <= d%:E)%E := le_trans close (lee_tofin d_cap).
have [j [I_abs_E j_small]] := tail_bound E E_measured (fun x hx => hx.1) E_cap.
have I_E := @nested_subset_integral_finite_difference R X mu _ B A b a measure_mu BA I_B integral_A.
have [y [iy hy]] := @measure_integral_absolute_bound R X mu measure_mu _ _ I_E.
have iy' : is_measure_subset_integral mu E (real_total_integrand (fun x => `|u x|)) y.
  apply: (measure_integral_graph_equivalent _ iy)=> x z.
  case: (pselect (E x))=> Ex.
  - rewrite partial_function_zero_extension_on // real_total_integrand_graph; split.
    + move=> [t [val abs_t]].
      rewrite partial_function_zero_extension_on // real_total_integrand_graph in val.
      by rewrite -val abse_EFin in abs_t.
    move=> <-; exists (u x)%:E; split.
      by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
    exact: abse_EFin.
  rewrite partial_function_zero_extension_off //; split.
  - move=> [t [val abs_t]].
    by rewrite partial_function_zero_extension_off // in val; rewrite val abse0 in abs_t.
  move=> ->; exists 0%E; split.
  - by rewrite partial_function_zero_extension_off //.
  by rewrite abse0.
have absolute_value := measure_integral_unique iy' I_abs_E.
have cost : `|b-a| < e*v/4.
  move: hy; rewrite absolute_value abse_EFin lee_fin -[a-b]opprB normrN.
  by move=> h; exact: le_lt_trans h j_small.
have volume_loss : 0 <= v-w.
  by move: sub_cap; rewrite B_volume volume lee_fin subr_ge0.
have bound1 : `|b-a|/w < e/2.
  rewrite ltr_pdivrMr //.
  apply: lt_le_trans cost _.
  have h := @ler_wpM2l R (e/2) (divr_ge0 (ltW e0) (ler0n R 2)) _ _ v_w.
  have equal : e/2*(v/2)=e*v/4 by field.
  by rewrite equal in h.
have bound2 : `|a|*((v-w)/(w*v)) <= e/2.
  have wv0 := mulr_gt0 w0 v0.
  rewrite mulrA ler_pdivrMr //.
  apply: le_trans (@ler_wpM2l R `|a| (normr_ge0 a) _ _ (le_trans loss q_cap)) _.
  have enlarge : `|a| <= `|a|+1 by rewrite lerDl.
  have h := @ler_wpM2r R q (ltW q0) _ _ enlarge.
  have equal : (`|a|+1)*q = e*v^+2/4.
    rewrite /q invfM; field; by rewrite gt_eqF ?pnatr_eq0.
  rewrite equal in h.
  apply: le_trans h _.
  have scaled := @ler_wpM2l R (e/2*v) (mulr_ge0 (divr_ge0 (ltW e0) (ler0n R 2)) (ltW v0)) _ _ v_w.
  have left : e/2*v*(v/2) = e*v^+2/4 by field.
  have right : e/2*v*w = (e/2)*(w*v) by ring.
  by rewrite left right in scaled.
have identity : b/w-a/v = (b-a)/w+a*((v-w)/(w*v)).
  rewrite invfM; field; by rewrite ?(gt_eqF v0) ?(gt_eqF w0).
rewrite identity.
apply: le_lt_trans (ler_normD _ _) _.
have iw0 : 0 <= w^-1 by rewrite invr_ge0 ltW.
rewrite (normrM (b-a) w^-1) (normrM a ((v-w)/(w*v))) (ger0_norm iw0)
  (ger0_norm (divr_ge0 volume_loss (ltW (mulr_gt0 w0 v0)))).
have hsum := ltr_leD bound1 bound2.
have halves : e/2+e/2=e by field.
by rewrite halves in hsum.
Qed.

End InterpolationExhaustedMean.
