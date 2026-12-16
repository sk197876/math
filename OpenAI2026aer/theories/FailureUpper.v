(** OpenAI (2026), Lemma 7.2. Upper bound for the quotient on a finite interval. *)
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
Section FailureUpper.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).

Variables (P : R -> R) (a b C K : R).

(** Source for [aer_failure_upper]: blueprint eq:ce:limitfrequency.
    The parameter is the radius. At the outer endpoint
    assume P below C. Use the barrier C+K-r/a to allow
    a small error in the differential inequality. *)
Lemma aer_failure_upper :
    0 < a -> 1 <= C -> b <= K* a -> P b < C ->
    (forall r, a <= r <= b -> exists d, D P r d /\
      (1 <= P r <= C+K -> -(1/2) <= r* d)) ->
    forall x, a <= x <= b -> P x <= C+K.
Proof.
move=> ap c1 bk high diff x /andP[ax xb].
have bp := lt_le_trans (lt_le_trans ap ax) xb.
have bka : b/a <= K by rewrite ler_pdivrMr.
pose f := fun r => -1* P r-a^-1* r.
have small : a^-1* b <= K by rewrite mulrC.
have start : C+K < P x -> f x <= -(C+K).
  move=> big; rewrite /f mulN1r.
  have xn := ltW (lt_le_trans ap ax).
  have ip : 0 < a^-1 by rewrite invr_gt0.
  have pos := mulr_ge0 (ltW ip) xn.
  by lra.
rewrite leNgt; apply/negP=> above.
have finish : -(C+K) < f b by rewrite /f mulN1r; lra.
have step r (hr : x <= r <= b) :
    exists d, D f r d /\ (f r = -(C+K) -> d < 0).
  have /andP[xr rb] := hr.
  have ar := le_trans ax xr.
  have rp := lt_le_trans ap ar.
  have [d [dp slope]] := diff r (introT andP (conj ar rb)).
  exists (-1* d-a^-1); split.
  - exact (has_real_curve_derivative_subtract (real_curve_derivative_scale (-1) dp)
      (scalar_slope_actual_derivative a^-1 r)).
  rewrite /f !mulN1r => meet.
  have ratio : 1 <= a^-1* r <= K.
    by rewrite mulrC ler_pdivlMr // mul1r ar /= ler_pdivrMr //; exact (le_trans rb bk).
  have /andP[low upper] := ratio.
  have mid : 1 <= P r <= C+K by apply/andP; split; lra.
  have le := slope mid.
  by rewrite -(ltr_pM2l rp) mulr0 mulrBr mulrN; lra.
have both := aer_no_upward_crossing xb (start above) step.
by lra.
Qed.
End FailureUpper.
