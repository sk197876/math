(** OpenAI (2026), Lemma 7.2. Lower bound for the quotient on a finite interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureLower.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).

Variables (P : R -> R) (a b k K : R).

(** Source for [aer_failure_lower]: blueprint eq:ce:limitfrequency.
    The lower barrier is exponential in the ratio r/a.
    Its derivative is strictly below that of the quotient
    at every point of contact. *)
Lemma aer_failure_lower :
    0 < a -> 0 <= k -> b <= K* a -> -1 <= P a ->
    (forall r, a <= r <= b -> exists d, D P r d /\
      (P r <= -1 -> k* P r < r* d)) ->
    forall x, a <= x <= b -> -E (k* K) <= P x.
Proof.
move=> ap kn bk pa diff x /andP[ax xb].
have ia : 0 <= k/a := divr_ge0 kn (ltW ap).
pose f := fun t => -1* P t-E (k/a* t).
have fa : f a <= 0.
  have low : 1 <= E (k/a* a).
    by rewrite -[1](real_exponential_zero laws) real_exponential_order
      mulr_ge0 // ltW.
  rewrite /f mulN1r; lra.
have step r (hr : a <= r <= x) :
    exists d, D f r d /\ (f r = 0 -> d < 0).
  have /andP[ar rx] := hr.
  have rp := lt_le_trans ap ar.
  have [d [dp slope]] := diff r (introT andP (conj ar (le_trans rx xb))).
  exists (-1* d-k/a* E (k/a* r)); split.
  - exact (has_real_curve_derivative_subtract (real_curve_derivative_scale (-1) dp)
      (aer_inward_exponential_derivative (k/a) r)).
  have low : 1 <= E (k/a* r).
    by rewrite -[1](real_exponential_zero laws) real_exponential_order
      mulr_ge0 // ltW.
  rewrite /f !mulN1r => meet.
  have pr : P r <= -1 by lra.
  have less := slope pr.
  have scale : k <= r*(k/a).
    by rewrite mulrC; have := ler_wpM2l ia ar; rewrite divfK ?gt_eqF.
  have bound := ler_wpM2r (ltW (real_exponential_positive laws (k/a* r))) scale.
  have eqn : E (k/a* r) = -P r by lra.
  rewrite eqn !mulrN in bound.
  by rewrite -(ltr_pM2l rp) mulr0 mulrBr mulrN mulrA eqn mulrN; lra.
have upper := aer_no_upward_crossing ax fa step.
have le : E (k/a* x) <= E (k* K).
  rewrite real_exponential_order.
  have := ler_wpM2l ia (le_trans xb bk).
  by rewrite [K* a]mulrC mulrA divfK ?gt_eqF.
by rewrite /f mulN1r in upper; lra.
Qed.
End FailureLower.
