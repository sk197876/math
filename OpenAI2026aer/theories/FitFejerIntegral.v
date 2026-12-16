(** OpenAI (2026), Lemma 7.1. Averages against the finite kernel *)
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
  FitPhase FitCurve FitContinuous FitIntegral FitOrthogonality FitFejer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitFejerIntegral.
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

(** Source for [aer_fit_translated_phase]: blueprint eq:ce:inverse.
    Translation multiplies the coefficient of a frequency by a scalar. *)
Lemma aer_fit_translated_phase (f : R -> C) (k : int) x :
  ct f ->
  ct (fun t => f t*P (k%:~R*(x-t))) /\
  J (fun t => f t*P (k%:~R*(x-t))) =
    P (k%:~R*x)*J (fun t => f t*P ((-k)%:~R*t)).
Proof.
move=> cf.
have same : (fun t => f t*P (k%:~R*(x-t))) =
    (fun t => P (k%:~R*x)*(f t*P ((-k)%:~R*t))).
  by apply: funext=> t; rewrite intrN mulNr mulrBr aer_fit_phase_add; ring.
have c0 := aer_fit_continuous_product cf (@aer_fit_phase_continuous R ((-k)%:~R:R)).
rewrite same; split.
- exact (aer_fit_continuous_product (@aer_fit_continuous_constant R _) c0).
exact (aer_fit_integral_scale ab _ c0).
Qed.

(** Source for [aer_fit_fejer_moment]: blueprint eq:ce:inverse.
    When all nonzero frequencies vanish, only the diagonal
    survives in the double sum. *)
Lemma aer_fit_fejer_moment n x f z :
  ct f ->
  (forall k : int, J (fun t => f t*P (k%:~R*t)) =
    if k == 0 then z else 0) ->
  ct (fun t => f t*emb (F n (x-t))) /\
  J (fun t => f t*emb (F n (x-t))) = n%:R*z.
Proof.
move=> cf moment.
pose U (i j : 'I_n) t := f t*P ((i%:R-j%:R)*(x-t)).
have row i j : ct (U i j) /\ J (U i j) = if j == i then z else 0.
  have [cont eqn] := @aer_fit_translated_phase f (i%:Z-j%:Z) x cf.
  have feq : ((i%:Z-j%:Z)%:~R : R) = i%:R-j%:R by rewrite intrB.
  rewrite feq in cont eqn.
  split; first exact cont.
  rewrite /U eqn moment oppr_eq0 subr_eq0.
  case: (eqVneq j i)=> [->|ne].
  - by rewrite !subrr eqxx mul0r aer_fit_phase_zero mul1r.
  have dif : (i%:Z : int) != j%:Z.
    change (is_true (i != j)); by rewrite eq_sym.
  by rewrite (negbTE dif) mulr0.
pose V (i : 'I_n) t := \sum_(j<n) U i j t.
have line i : ct (V i) /\ J (V i) = z.
  have [ci eqn] := @aer_fit_integral_ordinal R n (U i) (fun j => (row i j).1).
  split; first exact ci.
  rewrite /V eqn (bigD1 i) //= (row _ _).2 eqxx.
  by rewrite big1 ?addr0 // => j ne; rewrite (row _ _).2 (negbTE ne).
have same : (fun t => f t*emb (F n (x-t))) =
    (fun t => \sum_(i<n) V i t).
  apply: funext=> t; rewrite aer_fit_fejer_modes mulr_sumr.
  by apply: eq_bigr=> i _; rewrite mulr_sumr.
have [cg value] := @aer_fit_integral_ordinal R n V (fun i => (line i).1).
rewrite same; split; first exact cg.
rewrite value mulr_natl.
have sum : \sum_(i<n) z = z *+ n by rewrite sumr_const card_ord.
rewrite -sum.
by apply: eq_bigr=> i _; exact (line i).2.
Qed.

(** Source for [aer_fit_fejer_mass]: blueprint eq:ce:inverse.
    The integral of the unnormalised kernel is the length
    of the period times the number of frequencies. *)
Theorem aer_fit_fejer_mass n x :
  ct (fun t => emb (F n (x-t))) /\
  J (fun t => emb (F n (x-t))) = emb (n%:R*len).
Proof.
have moment (k : int) : J (fun t => 1*P (k%:~R*t)) =
    if k == 0 then emb len else 0.
  rewrite -(@aer_fit_orthogonality R k).
  by congr J; apply: funext=> t; rewrite mul1r.
have same : (fun t => 1*emb (F n (x-t))) = (fun t => emb (F n (x-t)))
  by apply: funext=> t; rewrite mul1r.
have mass := aer_fit_fejer_moment n x (@aer_fit_continuous_constant R 1) moment.
by rewrite same -(@rmorph_nat _ _ emb n) -rmorphM in mass.
Qed.
End FitFejerIntegral.
