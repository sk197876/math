(** OpenAI (2026), Lemma 7.1. Quadratic remainder for an exponential *)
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
  FitPhase FitCurve FitContinuous FitIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitPhaseRemainder.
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
Local Notation J := (@aer_fit_integral R 1 2).
Local Notation vel x := (emb x*ii).

(** Source for [aer_fit_phase_increment]: blueprint eq:ce:inverse.
    Integrate the derivative on the positive interval [1,2].
    Factoring out the initial phase translates the increment
    back to the origin. *)
Lemma aer_fit_phase_increment (x : R) :
  J (fun t => vel x*P (x*t)) = (P x-1)*P x.
Proof.
have ab : (1:R) <= 2 by lra.
have ct0 := aer_fit_continuous_product (aer_fit_continuous_constant (vel x))
  (aer_fit_phase_continuous x).
have dv t (_ : 1 <= t <= 2) :
    dc (fun s => P (x*s)) t (vel x*P (x*t)).
  rewrite -mulrA; exact: aer_fit_phase_derivative.
have last : x*2 = x+x by ring.
by rewrite (@aer_fit_integral_primitive R 1 2 ab _ _ ltr01 ct0 dv)
  last aer_fit_phase_add mulr1 mulrBl mul1r.
Qed.

(** Source for [aer_fit_phase_linear_bound]: blueprint eq:ce:inverse.
    The exponential is globally Lipschitz. *)
Lemma aer_fit_phase_linear_bound (x : R) : N (P x-1) <= 2* `|x|.
Proof.
have ab : (1:R) <= 2 by lra.
have ct0 := aer_fit_continuous_product (aer_fit_continuous_constant (vel x))
  (aer_fit_phase_continuous x).
have cap t (_ : 1 <= t <= 2) : N (vel x*P (x*t)) <= `|x|.
  by rewrite !complex_modulus_mul complex_modulus_real aer_fit_imaginary_modulus
    aer_fit_phase_modulus !mulr1.
have le := aer_fit_integral_bound ab ct0 (normr_ge0 _) cap.
have diff : (2:R)-1 = 1 by lra.
by rewrite aer_fit_phase_increment complex_modulus_mul aer_fit_phase_modulus
  mulr1 diff mul1r in le.
Qed.

(** Source for [aer_fit_phase_difference_bound]: blueprint
    eq:ce:inverse. The increment bound is independent of the base point. *)
Lemma aer_fit_phase_difference_bound (x y : R) : N (P x-P y) <= 2* `|x-y|.
Proof.
have eqn : P x-P y = (P (x-y)-1)*P y
  by rewrite mulrBl mul1r -aer_fit_phase_add subrK.
by rewrite eqn complex_modulus_mul aer_fit_phase_modulus mulr1;
  exact: aer_fit_phase_linear_bound.
Qed.

(** Source for [aer_fit_phase_remainder]: blueprint eq:ce:inverse.
    Bound the difference of the derivative and its initial value,
    then integrate on the same interval. *)
Theorem aer_fit_phase_remainder (x : R) :
  N (P x-1-vel x) <= 4* `|x|^+2.
Proof.
have ab : (1:R) <= 2 by lra.
have ct0 := aer_fit_continuous_product (aer_fit_continuous_constant (vel x))
  (aer_fit_phase_continuous x).
have ct1 := aer_fit_continuous_constant (vel x*P x).
have cap t (hit : 1 <= t <= 2) :
    N (vel x*P (x*t)-vel x*P x) <= `|x|*(2* `|x|).
  rewrite -mulrBr complex_modulus_mul [N (vel x)]complex_modulus_mul
    complex_modulus_real aer_fit_imaginary_modulus mulr1.
  apply: ler_wpM2l; first exact: normr_ge0.
  apply: le_trans (aer_fit_phase_difference_bound _ _) _.
  have eqn : x*t-x = (t-1)*x by ring.
  have low : `|t-1| <= 1 by move/andP: hit=> [lo hi]; rewrite ler_norml; apply/andP; split; lra.
  rewrite eqn normrM; exact (ler_wpM2l (ler0n _ _) (ler_piMl (normr_ge0 _) low)).
have nn := mulr_ge0 (normr_ge0 x) (mulr_ge0 (ler0n R 2) (normr_ge0 x)).
have le := aer_fit_integral_bound ab (aer_fit_continuous_difference ct0 ct1) nn cap.
have diff : (2:R)-1 = 1 by lra.
rewrite (aer_fit_integral_difference ab ct0 ct1) aer_fit_phase_increment
  (aer_fit_integral_constant ab) diff rmorph1 mul1r mul1r -mulrBl
  complex_modulus_mul aer_fit_phase_modulus mulr1 in le.
have same : 2*(`|x|*(2* `|x|)) = 4* `|x|^+2 by ring.
by rewrite same in le.
Qed.
End FitPhaseRemainder.
