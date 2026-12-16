(** OpenAI (2026), Lemma 7.2. The precision in the comparison of heights. *)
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
Section FailurePrecision.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_failure_precision_choice]: blueprint eq:ce:limitfrequency.
    The precision can be fixed as soon as the ratio of
    the radii and the bound at the outer endpoint are known. *)
Lemma aer_failure_precision_choice (C K : R) :
    1 <= C -> 1 <= K ->
    exists u, 0 < u <= 1/100 /\ 3072* u*(C+K) <= 1.
Proof.
move=> c1 k1.
have pos : 0 < 3072*(C+K) by lra.
pose u := Num.min (1/100:R) (1/(3072*(C+K))).
exists u; split.
- by rewrite /u lt_min !divr_gt0 //= ge_min lexx.
have le : u <= 1/(3072*(C+K)) by rewrite ge_min lexx orbT.
by move: le; rewrite ler_pdivlMr //; move=> le; lra.
Qed.

(** Source for [aer_failure_allowance]: blueprint eq:ce:limitfrequency.
    Choose the perturbation d in advance and bound the
    absolute error by a fixed smaller multiple of d. *)
Lemma aer_failure_allowance (u L0 v : R) :
    0 < u -> 0 < L0 -> 0 < v ->
    exists d e, [ /\ 0 < d, 0 < e <= d, e <= u* d & L0*(d+d) < v ].
Proof.
move=> up lp vp.
pose d := v/(4* L0).
have dp : 0 < d by rewrite /d divr_gt0 // mulr_gt0.
have pay : 4* L0* d = v by rewrite /d mulrC divfK // gt_eqF // mulr_gt0.
exists d,(Num.min d (u* d)); split=> //.
- by rewrite lt_min dp mulr_gt0 //= ge_min lexx.
- by rewrite ge_min lexx orbT.
by lra.
Qed.
End FailurePrecision.
