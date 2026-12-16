(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The weight of the height in a fixed neighbourhood. *)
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
From OpenAI2026aer Require Import HeightRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutHeightRate.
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
Variable K : set X.
Local Notation z0 := (aer_restricted_real K z).
Local Notation weight := (fun x => 2 * p%:R*(z0 x)^+2*h x).

(** Source for [aer_cut_height_rate]: blueprint in:frequency,
    eq:in:heightidentity. The second radial derivative vanishes
    outside the ball, including its boundary. Hence the same
    fixed restriction serves for the height and its derivative. *)
Theorem aer_cut_height_rate :
  (3 <= p)%N -> (forall x, ~ K x -> r^+2 <= t x) ->
  aer_radial_integrals mu p.-1 t weight I J ->
  [ /\ int (fun x => a*aer_psi p r (t x)*(z x)^+2*h x) (H s),
    int (fun x => a*(2 * p%:R)/r^+2*aer_psi p.-1 r (t x)*t x*(z x)^+2*h x) j &
    D H s (-(j-m%:R*H s)) ].
Proof.
move=> p3 outside moments.
have [first second rate] := @aer_height_rate_integrals R X mu mm m p t z0 h I J s moments.
have r0 := real_exponential_positive laws (-s).
split=> //.
- move: first; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x; rewrite /aer_restricted_real.
  case: asboolP=> // kx.
  by rewrite (aer_psi_outside (leq_trans (erefl true : (2 <= 3)%N) p3)
    r0 (outside _ kx)) mulr0 !mul0r.
move: second; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> x; rewrite /aer_restricted_real.
case: asboolP=> // kx.
have p2 : (2 <= p.-1)%N by case: p p3=> [|p0].
by rewrite (aer_psi_outside p2 r0 (outside _ kx)) mulr0 !mul0r.
Qed.
End CutHeightRate.
