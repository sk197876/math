(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The integrated derivative of a polynomial radial weight. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RateIntegral.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (m p : nat) (t f : X -> R) (I J : R -> R).
Variable s : R.
Local Notation r := (E (-s)).
Local Notation a := (E (m%:R*s)).
Local Notation u := (E (2*s)).

(** Source for [aer_inverse_radius_square]: blueprint in:new-variables,
    eq:in:variables. *)
Lemma aer_inverse_radius_square : u = (r^+2)^-1.
Proof.
rewrite expr2 -(real_exponential_add laws) -real_exponential_negative_inverse.
by congr (E _); ring.
Qed.

(** Source for [aer_radial_normalisation]: blueprint in:new-variables,
    eq:in:variables. The factor of the signed mass contains two
    further powers of the radius. *)
Lemma aer_radial_normalisation : E ((m%:R-2)*s) = r^+2*a.
Proof.
rewrite expr2 -!(real_exponential_add laws).
by congr (E _); ring.
Qed.

(** Source for [aer_rate_integrals]: blueprint in:frequency,
    eq:in:horizontalidentity. Compute the normalised mass and
    its rate from two unnormalised integrals. *)
Theorem aer_rate_integrals :
  aer_radial_integrals mu p t f I J ->
  int (fun x => r^+2*(a*aer_phi p r (t x))*f x)
    (aer_normalised_moment (m%:R-2) I s) /\
  int (fun x => a*aer_psi p r (t x)*t x*f x)
    (2*a*J u).
Proof.
move=> moments.
have u0 := real_exponential_positive laws (2*s).
split.
- have ii := real_total_integral_scale mm (E ((m%:R-2)*s)) (aer_radial_moment moments u0).
  move: ii; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x.
  by rewrite /aer_phi aer_radial_normalisation aer_inverse_radius_square; ring.
have ji := real_total_integral_scale mm (2*a) (aer_radial_derivative_moment moments u0).
move: ji; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> x.
by rewrite /aer_psi /aer_phi /aer_radial_rate aer_inverse_radius_square; ring.
Qed.

(** Source for [aer_mass_rate]: blueprint in:frequency,
    eq:in:horizontalidentity. The derivative in inward time
    has the opposite sign. *)
Theorem aer_mass_rate :
  aer_radial_integrals mu p t f I J ->
  D (aer_normalised_moment (m%:R-2) I) s
    (-((2-m%:R)*aer_normalised_moment (m%:R-2) I s+2*a*J u)).
Proof.
move=> moments.
have same : aer_moment_outward_derivative (m%:R-2) I J s =
    (2-m%:R)*aer_normalised_moment (m%:R-2) I s+2*a*J u.
  rewrite /aer_moment_outward_derivative aer_radial_normalisation.
  have inv : u*r^+2 = 1 by rewrite aer_inverse_radius_square mulVf
    ?gt_eqF ?exprn_gt0 ?(real_exponential_positive laws).
  by rewrite (mulrA (2*u) (r^+2) a) -(mulrA 2 u (r^+2)) inv mulr1; ring.
rewrite -same; exact: (aer_normalised_moment_derivative mm moments _ _).
Qed.
End RateIntegral.
