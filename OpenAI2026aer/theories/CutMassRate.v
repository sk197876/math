(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The weights for the mass in a fixed neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation.
From Federer Require Import FlatExponentialPowerBound.
From OpenAI2026aer Require Import RadialWeights.
From mathcomp Require Import functions.
From Federer Require Import MeasurePushforward MeasureSubsetIntegral.
From OpenAI2026aer Require Import RateIntegral RealIntegrals MassExcess MassLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutMassRate.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (m p : nat) (t rho : X -> R) (I J : R -> R).
Variable s : R.
Local Notation r := (E (-s)).
Local Notation a := (E (m%:R*s)).
Local Notation u := (E (2*s)).
Variables K S : set X.
Local Notation cut := (aer_restricted_real K).
Local Notation mass x := (r^+2*(a*aer_phi p r (t x))).
Local Notation rate x := (a*aer_psi p r (t x)*(rho x)^+2).

(** Source for [aer_cut_mass_rate]: blueprint in:frequency,
    eq:in:horizontalidentity. For differentiation one can retain
    a fixed compact set K containing all smaller balls. *)
Theorem aer_cut_mass_rate :
  (2 <= p)%N -> K `<=` S ->
  (forall x, K x -> t x = (rho x)^+2) ->
  (forall x, S x -> ~ K x -> r^+2 <= t x) ->
  aer_radial_integrals mu p (cut t) (cut (fun _ => 1)) I J ->
  int (aer_restricted_real S (fun x => mass x)) (aer_normalised_moment (m%:R-2) I s) /\
  int (aer_restricted_real S (fun x => rate x)) (2*a*J u).
Proof.
move=> p2 ks square outside moments.
have [first second] := aer_rate_integrals mm m s moments.
have r0 := real_exponential_positive laws (-s).
split.
- move: first; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x; rewrite /aer_restricted_real.
  case: asboolP=> kx; first by rewrite (asboolT (ks x kx)) mulr1.
  rewrite mulr0; case: asboolP=> // sx.
  by rewrite (aer_phi_outside (leq_trans (erefl true : (1 <= 2)%N) p2)
    r0 (outside _ sx kx)) !mulr0.
move: second; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> x; rewrite /aer_restricted_real.
case: asboolP=> kx; first by rewrite (asboolT (ks x kx)) mulr1 (square x kx).
rewrite mulr0; case: asboolP=> // sx.
by rewrite (aer_psi_outside p2 r0 (outside _ sx kx)) mulr0 mul0r.
Qed.
End CutMassRate.
