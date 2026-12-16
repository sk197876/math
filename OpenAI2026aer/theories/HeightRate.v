(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The outward logarithmic derivative of the height. *)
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
From OpenAI2026aer Require Import RateIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightRate.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (m p : nat) (t z h : X -> R) (I J : R -> R).
Variable s : R.
Local Notation r := (E (-s)).
Local Notation a := (E (m%:R*s)).
Local Notation u := (E (2*s)).
Local Notation H := (aer_normalised_moment m%:R I).
Local Notation j := (2*u*a*J u).
Local Notation weight := (fun x => 2 * p%:R*(z x)^+2*h x).

(** Source for [aer_height_rate_integrals]: blueprint in:frequency,
    eq:in:heightidentity. The factor h depends on the plane and
    the point, independently of s. *)
Theorem aer_height_rate_integrals :
  aer_radial_integrals mu p.-1 t weight I J ->
  [ /\ int (fun x => a*aer_psi p r (t x)*(z x)^+2*h x) (H s),
    int (fun x => a*(2 * p%:R)/r^+2*aer_psi p.-1 r (t x)*t x*(z x)^+2*h x) j &
    D H s (-(j-m%:R*H s)) ].
Proof.
move=> moments.
have u0 := real_exponential_positive laws (2*s).
split.
- have ii := real_total_integral_scale mm a (aer_radial_moment moments u0).
  move: ii; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x.
  by rewrite /aer_psi /aer_phi aer_inverse_radius_square; ring.
- have ji := real_total_integral_scale mm (2*u*a) (aer_radial_derivative_moment moments u0).
  move: ji; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x.
  by rewrite /aer_psi /aer_phi /aer_radial_rate aer_inverse_radius_square; ring.
exact: (aer_normalised_moment_derivative mm moments m%:R s).
Qed.
End HeightRate.
