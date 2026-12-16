(** OpenAI (2026), Lemma 7.2. The two measures in the signed mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation.
From Federer Require Import FlatExponentialPowerBound.
From OpenAI2026aer Require Import RadialWeights GaussianDifferentiation FailureOutwardDerivative FailureOutwardIntegral.

From mathcomp Require Import functions.
From Federer Require Import MeasurePushforward MeasureSubsetIntegral.
From OpenAI2026aer Require Import RealIntegrals MassExcess MassLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureOutwardSigned.
Variables (R : realType) (X Y : choiceType).
Local Notation D := (@has_real_curve_derivative R).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R) (P : X -> Y).
Hypotheses (mm : is_measure mu) (mn : is_measure nu).
Variables (m : nat) (q : R) (t : Y -> R) (K S : set Y).
Local Notation mass := (aer_mass_excess S (measure_pushforward P mu) nu q).
Local Notation Z := (P @^-1` K).
Local Notation cut := (aer_restricted_real K).
Local Notation pre := (aer_restricted_real Z).
Variables I J B C : R -> R.
Local Notation beta x := (((x:R)^+2)^-1).
Local Notation A := (fun x => x^+2*(I (beta x) - q* B (beta x))).
Local Notation F := (fun x => A x/x^+m).
Variable r : R.
Local Notation u := (beta r).
Local Notation M := (2*(J u-q* C u)).

(** Source for [aer_failure_outward_signed]: blueprint ce:failed,
    eq:ce:limitidentities. The signed mass is differentiated
    by separating the two positive measures. The moment which
    occurs in the horizontal identity is unnormalised. *)
Theorem aer_failure_outward_signed :
    0 < r -> K `<=` S -> (forall x, S (P x)) ->
    (forall y, S y -> ~ K y -> r^+2 <= t y) ->
    aer_radial_integrals mu 4 (pre (fun x => t (P x))) (pre (fun _ => 1)) I J ->
    aer_radial_integrals nu 4 (cut t) (cut (fun _ => 1)) B C ->
    [ /\ mass (fun y => r^+2*(1* aer_phi 4 r (t y))) (A r),
      mass (fun y => 1* aer_psi 4 r (t y)* t y) M &
      exists x, D F r x /\ r* x = ((2-m%:R)* A r+M)/r^+m ].
Proof.
move=> rp ks proj outside first second.
have [i1 j1] := @aer_failure_outward_integral R X mu mm (fun x => t (P x)) I J
  Z setT r rp (fun _ _ => Logic.I) (fun x _ => outside _ (proj x)) first.
have [i2 j2] := @aer_failure_outward_integral R Y nu mn t B C K S r rp ks outside second.
have full (f : X -> R) : aer_restricted_real setT f = f.
  by apply: funext=> x; rewrite /aer_restricted_real asboolT.
rewrite !full in i1 j1.
split.
- exists (r^+2* I u),(r^+2* B u); split; last by ring.
  + exact: (@aer_real_pushforward R X mu mm Y P (fun y => r^+2*(1* aer_phi 4 r (t y))) _ i1).
  exact: (aer_restricted_integral S nu _ _).2 i2.
- exists (2* J u),(2* C u); split; last by ring.
  + exact: (@aer_real_pushforward R X mu mm Y P (fun y => 1* aer_psi 4 r (t y)* t y) _ j1).
  exact: (aer_restricted_integral S nu _ _).2 j2.
apply: (@aer_failure_outward_mass R m (fun x => I x-q* B x) (fun x => J x-q* C x) _ r rp).
move=> x xp.
have rate := has_real_curve_derivative_subtract (aer_radial_derivative mm first xp)
  (real_curve_derivative_scale q (aer_radial_derivative mn second xp)).
have same : -J x-q*(-C x) = -(J x-q* C x) by ring.
by rewrite same in rate.
Qed.
End FailureOutwardSigned.
