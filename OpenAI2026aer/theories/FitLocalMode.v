(** OpenAI (2026), Lemma 7.1. A cut-off exponential with bounded frequency *)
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

Section FitLocalMode.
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
Variables (u : nat -> R -> C) (d : nat) (M : R).
Local Notation f := (u 0%N).
Hypotheses (cont : forall j, (j <= d.+2)%N -> ct (u j))
  (off : forall j, (j < d.+2)%N -> u j pi = 0 /\ u j up = 0)
  (der : forall j, (j < d.+2)%N -> forall t, pi <= t <= up -> dc (u j) t (u j.+1 t))
  (mp : 0 <= M)
  (bounded : forall j, (j <= d.+2)%N -> forall t, pi <= t <= up -> N (u j t) <= M).
Variables (a : R).
Hypothesis small : `|a| <= 1.
Local Notation z := (P (-(a*len))).
Local Notation g := (fun t => z*(f t*P (a*t))).
Local Notation poly := (coeff g).
Local Notation B := (3^+d.+2*(2*M)).

(** Source for [aer_fit_local_moment]: blueprint eq:ce:inverse.
    Translating the period and multiplying by a frequency
    leaves one shifted frequency in the moment integral. *)
Lemma aer_fit_local_moment (n : int) :
  N (poly n)*len = N (J (fun t => f t*P ((a-n%:~R)*t))).
Proof.
have pos := addr_gt0 pp pp.
have same : (fun t => g t*mode (-n) t) =
    (fun t => z*(f t*P ((a-n%:~R)*t))).
  by apply: funext=> t; rewrite intrN mulrBl mulNr aer_fit_phase_add; ring.
have cg := aer_fit_continuous_product (@cont 0%N (leq0n _))
  (@aer_fit_phase_continuous R (a-n%:~R)).
have eqn := congr1 N (aer_fit_harmonic_scale g n).
rewrite /aer_fit_harmonic_moment same (aer_fit_integral_scale ab _ cg)
  (complex_modulus_mul (poly n) (emb len)) (complex_modulus_mul z _)
  complex_modulus_real aer_fit_phase_modulus mul1r (ger0_norm (ltW pos)) in eqn.
exact eqn.
Qed.

(** Source for [aer_fit_local_coefficient]: blueprint eq:ce:inverse.
    The same bound on the derivatives of the cutoff applies
    to every shift of absolute value at most one. *)
Lemma aer_fit_local_coefficient (n : int) :
  (v n)^+d.+2*N (poly n) <= B.
Proof.
have pos := addr_gt0 pp pp.
rewrite -(ler_pM2r pos) -mulrA aer_fit_local_moment -[B*len]mulrA.
have first := @aer_fit_mode_bound R pi up ab f (a-n%:~R) M
  (@cont 0%N (leq0n _)) mp (@bounded 0%N (leq0n _)).
have high := @aer_fit_integration_decay R pi up pp ab u d.+2 (a-n%:~R) M
  cont off der mp (@bounded _ (leqnn _)).
have gap : up-pi = len by rewrite [up]addrC addrK.
rewrite gap [len*M]mulrC [2*(M*len)]mulrA in first high.
exact (@aer_fit_fractional_frequency R n a (2*M*len) _ d.+2 small
  (complex_modulus_ge0 _) first high).
Qed.

(** Source for [aer_fit_local_weight]: blueprint eq:ce:inverse.
    Charge two more derivatives for absolute summability. *)
Lemma aer_fit_local_weight : W d poly (4*B).
Proof.
apply: aer_fit_circle_decay; last exact: aer_fit_local_coefficient.
by rewrite mulr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n.
Qed.

(** Source for [aer_fit_local_expansion]: blueprint eq:ce:inverse.
    Return to coordinates centred at zero. This is the Fourier
    expansion used after dilation of a chart. *)
Theorem aer_fit_local_expansion y :
  `|y| < pi -> series poly y = f (y+len)*P (a*y).
Proof.
move=> inside.
have cg := aer_fit_continuous_product (@aer_fit_continuous_constant R z)
  (aer_fit_continuous_product (@cont 0%N (leq0n _)) (@aer_fit_phase_continuous R a)).
have cap t (hit : pi <= t <= up) : N (g t) <= M.
  rewrite !complex_modulus_mul !aer_fit_phase_modulus mul1r mulr1.
  exact (@bounded 0%N (leq0n _) t hit).
have room : pi < y+len < up.
  move: inside; rewrite ltr_norml=> /andP[lo hi]; by apply/andP; split; lra.
have formula := aer_fit_fourier_inversion cg cap (aer_fit_circle_absolute aer_fit_local_weight)
  room.
have same : (fun i => poly i*mode i (y+len)) = (fun i => poly i*mode i y).
  by apply: funext=> i; rewrite /= [i%:~R*(y+len)]mulrDr aer_fit_phase_add aer_fit_phase_period mulr1.
have shifted : g (y+len) = f (y+len)*P (a*y).
  rewrite [a*(y+len)]mulrDr aer_fit_phase_add.
  have cancel : P (-(a*len))*P (a*len) = 1
    by rewrite -aer_fit_phase_add addNr aer_fit_phase_zero.
  by rewrite mulrCA [P _*(P _*_)]mulrCA cancel mulr1.
by rewrite /aer_fit_synthesis same shifted in formula.
Qed.
End FitLocalMode.
