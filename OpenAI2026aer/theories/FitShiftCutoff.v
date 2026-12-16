(** OpenAI (2026), Lemma 7.1. Localisation after extracting the integral frequency *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology set_interval normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactInterval ContactPrimitive
  FitPhase FitCurve FitContinuous FitIntegral FitOrthogonality FitFejer FitFejerIntegral.
From Federer Require Import CurveArcLength StieltjesIntegral StieltjesMonotone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.
From OpenAI2026aer Require Import FitFejerUniqueness FitSumUP FitSumExistence FitSum FitSynthesis.
From OpenAI2026aer Require Import FitIntegrateParts FitCircleWeight FitInverse.
From OpenAI2026aer Require Import FitCircleCutoff FitLocalMode.

Section FitShiftCutoff.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation c := (@aer_fit_complex R).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation dc := (@aer_fit_derivative R).
Local Notation sc f := (continuous (f : line -> line)).
Local Notation len := (pi+pi).
Local Notation up := (pi+len).
Local Notation J := (@aer_fit_integral R pi up).
Local Notation pp := (real_trigonometry_pi_positive basic).
Local Notation F := (@aer_fit_fejer R).
Local Notation ab := (@aer_fit_period_order R).
Local Notation CR := (restricted_space emb C^o).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation series a := (@aer_fit_synthesis R _ R a mode).
Local Notation coeff := (@aer_fit_harmonic_coefficient R).
Local Notation W := (@aer_fit_circle_weight R).
Local Notation v n := (1+ `|n%:~R:R|).


(** Source for [aer_fit_shift_cutoff]: blueprint eq:ce:inverse.
    Place a plateau at the prescribed centre of a period.
    For every frequency of absolute value at most one, the
    product has the same weighted bound. *)
Theorem aer_fit_shift_cutoff c r w d :
  0 < r -> 0 < w -> `|c|+r+w < pi ->
  exists (u : R -> C) M, [/\ 0 < M,
    (forall y, N (u y) <= 1),
    (forall y, `|y-c| <= r -> u y = 1),
    (forall y, r+w <= `|y-c| -> u y = 0) &
    forall a, `|a| <= 1 -> exists b,
      W d b M /\ forall y, `|y| < pi -> series b y = u y*P (a*y)].
Proof.
move=> rp wp room.
pose low := len+c-r-w.
pose high := len+c+r.
have c1 := ler_norm c.
have c2 : -c <= `|c| by rewrite -[leRHS]normrN; exact: ler_norm.
have left : pi < low by rewrite /low; lra.
have right : high+w < up by rewrite /high; lra.
have mid : low+w <= high by rewrite /low /high; lra.
have [U [M [mp smooth off der plate]]] :=
  @aer_fit_circle_cutoff R low high w d.+2 left wp mid right.
pose u y := U 0%N (y+len).
pose D0 := 4*(3^+d.+2*(2*M)).
exists u, D0; split.
- have two : (0:R) < 2 by [].
  have three : (0:R) < 3 by [].
  have four : (0:R) < 4 by [].
  exact (mulr_gt0 four (mulr_gt0 (exprn_gt0 d.+2 three) (mulr_gt0 two mp))).
- move=> y; by have [_ _ le] := plate (y+len).
- move=> y; rewrite ler_norml=> /andP[lo hi].
  have [_ eqn _] := plate (y+len).
  by apply: eqn; rewrite /low /high; apply/andP; split; lra.
- move=> y far; have [out _ _] := plate (y+len); apply: out.
  case: (lerP 0 (y-c))=> sign.
  + rewrite ger0_norm // in far; right; by rewrite /high; lra.
  rewrite (ler0_norm (ltW sign)) in far; left; by rewrite /low; lra.
move=> a small.
have cont j (jd : (j <= d.+2)%N) := (smooth j jd).1.
have bd j (jd : (j <= d.+2)%N) := (smooth j jd).2.
have ends j (_ : (j < d.+2)%N) := off j.
have rate j (_ : (j < d.+2)%N) t (_ : pi <= t <= up) := der j t.
have weight := @aer_fit_local_weight R U d M cont ends rate (ltW mp) bd a small.
have expand := @aer_fit_local_expansion R U d M cont ends rate (ltW mp) bd a small.
by eexists; split; [exact weight | exact expand].
Qed.
End FitShiftCutoff.
