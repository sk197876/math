(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The outward logarithmic derivative of the signed mass. *)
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
From OpenAI2026aer Require Import CutMassRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedMassRate.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variables X Y : choiceType.
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R) (P : X -> Y).
Hypotheses (mm : is_measure mu) (mn : is_measure nu).
Variables (m p : nat) (q : R) (t rho : Y -> R) (K S : set Y).
Local Notation mass := (aer_mass_excess S (measure_pushforward P mu) nu q).
Local Notation Z := (P @^-1` K).
Local Notation cut := (aer_restricted_real K).
Local Notation pre := (aer_restricted_real Z).
Variables I J B C : R -> R.
Local Notation norm := (aer_normalised_moment (m%:R-2)).
Local Notation A := (fun s => norm I s - q*norm B s).
Variable s : R.
Local Notation r := (E (-s)).
Local Notation a := (E (m%:R*s)).
Local Notation u := (E (2*s)).
Local Notation M := (2*a*J u-q*(2*a*C u)).

(** Source for [aer_signed_mass_rate]: blueprint in:frequency,
    eq:in:horizontalidentity. The projected and reference
    measures have separate moments. *)
Theorem aer_signed_mass_rate :
  (2 <= p)%N -> K `<=` S -> (forall x, S (P x)) ->
  (forall y, K y -> t y = (rho y)^+2) ->
  (forall y, S y -> ~ K y -> r^+2 <= t y) ->
  aer_radial_integrals mu p (pre (fun x => t (P x))) (pre (fun _ => 1)) I J ->
  aer_radial_integrals nu p (cut t) (cut (fun _ => 1)) B C ->
  [ /\ mass (fun y => r^+2*(a*aer_phi p r (t y))) (A s),
    mass (fun y => a*aer_psi p r (t y)*(rho y)^+2) M &
    D A s (-((2-m%:R)*A s+M)) ].
Proof.
move=> p2 ks proj square outside first second.
have [i1 j1] := @aer_cut_mass_rate R X mu mm m p (fun x => t (P x))
  (fun x => rho (P x)) I J s Z setT p2 (fun _ _ => Logic.I)
  (fun x kx => square _ kx) (fun x _ => outside _ (proj x)) first.
have [i2 j2] := @aer_cut_mass_rate R Y nu mn m p t rho B C s K S p2 ks square outside second.
have full (f : X -> R) : aer_restricted_real setT f = f.
  by apply: funext=> x; rewrite /aer_restricted_real asboolT.
rewrite !full in i1 j1.
split.
- exists (norm I s),(norm B s); split=> //.
  + exact: (@aer_real_pushforward R X mu mm Y P (fun y => r^+2*(a*aer_phi p r (t y))) _ i1).
  exact: (aer_restricted_integral S nu _ _).2 i2.
- exists (2*a*J u),(2*a*C u); split=> //.
  + exact: (@aer_real_pushforward R X mu mm Y P (fun y => a*aer_psi p r (t y)*(rho y)^+2) _ j1).
  exact: (aer_restricted_integral S nu _ _).2 j2.
have rate := has_real_curve_derivative_subtract (aer_mass_rate mm m s first)
  (real_curve_derivative_scale q (aer_mass_rate mn m s second)).
have same : -((2-m%:R)*norm I s+2*a*J u)-q*(-((2-m%:R)*norm B s+2*a*C u)) =
    -((2-m%:R)*A s+M) by ring.
by rewrite same in rate.
Qed.
End SignedMassRate.
