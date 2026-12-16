(** OpenAI (2026), Corollary 2.8. The pointwise Gaussian
    bound under polynomial growth of the support estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import FlatExponentialPowerBound RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import GaussianDecay.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianPointwise.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

(** Source for [aer_gaussian_pointwise]: blueprint
    eq:lt:polynomial-dilation. The distance q is measured in
    units of the original radius. Near the last radius, use
    that radius in place of twice the distance. *)
Theorem aer_gaussian_pointwise (J : R) :
  0 < J -> exists K : R, 0 < K /\
    forall q A y T : R, 0 <= A -> 1 <= T -> q < T ->
    (forall t, 1 <= t <= T -> q < t -> y <= A*pow t J) ->
    E (-(q^+2/2))*y <= K*A.
Proof.
move=> jp.
have [C [cp decay]] := aer_gaussian_decay (ltW jp).
have kp : 0 < 1+C by rewrite ltr_wpDr // ltW.
exists (1+C); split=> // q A y T an one inside growth.
have en := ltW (real_exponential_positive laws (-(q^+2/2))).
case: (ltP q 1)=> hq.
- have le := @growth 1 (ltac:(by rewrite lexx one)) hq.
  rewrite real_power_one_base mulr1 in le.
  apply: (le_trans (ler_wpM2l en le)); apply: (ler_wpM2r an).
  have cmp : E (-(q^+2/2)) <= E 0.
    by rewrite real_exponential_order oppr_le0 divr_ge0 ?sqr_ge0 ?ler0n.
  apply: (le_trans cmp); by rewrite (real_exponential_zero laws) lerDl ltW.
have qp := lt_le_trans ltr01 hq.
have more : q < 2*q by rewrite ltr_pMl // ltr1n.
pose t := Num.min (2*q) T.
have low : 1 <= t by rewrite /t le_min (le_trans hq (ltW more)) one.
have upper : t <= T by rewrite /t ge_min lexx orbT.
have ht : q < t by rewrite /t lt_min more inside.
have le : t <= 2*q by rewrite /t ge_min lexx.
have hi := growth t (ltac:(by rewrite low upper)) ht.
have bound := le_trans hi (ler_wpM2l an (real_power_monotone (le_trans ler01 low) le jp)).
apply: (le_trans (ler_wpM2l en bound)).
rewrite [A*_]mulrC mulrA.
apply: (ler_wpM2r an).
apply: (le_trans (@decay q hq)).
have cut : C/q <= C by rewrite ler_pdivrMr //; exact (ler_peMr (ltW cp) hq).
by apply: (le_trans cut); rewrite lerDr.
Qed.
End GaussianPointwise.
