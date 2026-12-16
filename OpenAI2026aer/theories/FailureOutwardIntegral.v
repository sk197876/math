(** OpenAI (2026), Lemma 7.2. Two unnormalised mass integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation.
From Federer Require Import FlatExponentialPowerBound.
From OpenAI2026aer Require Import RadialWeights GaussianDifferentiation.

From mathcomp Require Import functions.
From Federer Require Import MeasurePushforward MeasureSubsetIntegral.
From OpenAI2026aer Require Import RealIntegrals MassExcess MassLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureOutwardIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (t : X -> R) (I J : R -> R).
Variables K S : set X.
Local Notation cut := (aer_restricted_real K).
Variable r : R.
Local Notation u := ((r^+2)^-1).
Local Notation m0 x := (r^+2*(1* aer_phi 4 r (t x))).
Local Notation m1 x := (1* aer_psi 4 r (t x)* t x).

(** Source for [aer_failure_outward_integral]: blueprint ce:failed,
    eq:ce:limitidentities. The radius may vary while the
    compact set of integration stays fixed. *)
Theorem aer_failure_outward_integral :
    0 < r -> K `<=` S -> (forall x, S x -> ~ K x -> r^+2 <= t x) ->
    aer_radial_integrals mu 4 (cut t) (cut (fun _ => 1)) I J ->
    int (aer_restricted_real S (fun x => m0 x)) (r^+2* I u) /\
    int (aer_restricted_real S (fun x => m1 x)) (2* J u).
Proof.
move=> rp ks outside moments.
have up : 0 < u by rewrite invr_gt0 exprn_gt0.
have first := real_total_integral_scale mm (r^+2) (aer_radial_moment moments up).
have second := real_total_integral_scale mm 2 (aer_radial_derivative_moment moments up).
split.
- move: first; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x; rewrite /aer_restricted_real.
  case: asboolP=> kx; first by rewrite (asboolT (ks x kx)) mulr1 mul1r.
  rewrite !mulr0; case: asboolP=> // sx.
  by rewrite (@aer_phi_outside R 4 _ _ isT rp (outside _ sx kx)) !mulr0.
move: second; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> x; rewrite /aer_restricted_real.
case: asboolP=> kx.
- by rewrite (asboolT (ks x kx)) /aer_psi /aer_radial_rate /aer_phi; ring.
rewrite !mulr0; case: asboolP=> // sx.
by rewrite (@aer_psi_outside R 4 _ _ isT rp (outside _ sx kx)) mulr0 mul0r.
Qed.
End FailureOutwardIntegral.
