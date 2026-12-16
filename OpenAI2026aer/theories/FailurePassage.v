(** OpenAI (2026), Lemma 7.2. The estimate from one ball to the next. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailurePath FailurePropagation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailurePassage.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).

Variables (m K U : R).
Local Notation path := (@aer_failure_path R m).

(** Source for [aer_failure_passage]: blueprint eq:ce:limitfrequency.
    The mass X on an adjacent ball is bounded by the outer
    height about the new centre. At the inner radius both
    terms are bounded in terms of the mass Y at that centre.
    The number t is the common normalisation of the heights. *)
Definition aer_failure_passage (e t X Y : R) :=
  exists a b A H,
    [ /\ 0 < a <= b, b <= K* a, A b <= U* t, X <= U* H b &
      [ /\ H a <= U*(Y+e), -A a <= U*(Y+e) &
        forall r, a <= r <= b -> path e A H r ] ].

(** Source for [aer_failure_next]: blueprint eq:ce:limitfrequency.
    Choose a single constant controlling the absolute error
    and the lower bound on the next ball. *)
Lemma aer_failure_next v :
    0 <= m -> 1 <= K -> 1 <= U -> 0 < v ->
    exists d, 0 < d /\ forall e t X Y,
      0 < t -> e <= d* t -> v* t <= X ->
      aer_failure_passage e t X Y -> d* t <= Y.
Proof.
move=> mn k1 u1 vp.
have up := lt_le_trans ltr01 u1.
have [c [cp prop]] := @aer_failure_propagate R m K U (v/U) mn k1 (ltW up)
  (divr_gt0 vp up).
pose d := c/(2* U).
have two := mulr_gt0 (ltr0n R 2) up.
have dp : 0 < d := divr_gt0 cp two.
have eqn : d*(2* U) = c by rewrite /d divfK ?gt_eqF.
have dc : d <= c by have := ler_wpM2l (ltW dp) u1; lra.
exists d; split=> // e t X Y tp et vx [a [b [A [H
  [/andP[ap ab] bk last outer [hi low tests]]]]]].
have small := le_trans et (ler_wpM2r (ltW tp) dc).
have high : v/U* t <= H b.
  by rewrite mulrAC ler_pdivrMr // [H b * U]mulrC; exact (le_trans vx outer).
have bound : c* t <= U*(Y+e).
  case: (prop a b e t A H ap ab bk tp small last high tests)=> le.
  - exact (le_trans le hi).
  exact (le_trans le low).
have eqn0 : c* t = U*(d* t+d* t) by rewrite -eqn; ring.
rewrite eqn0 (ler_pM2l up) in bound.
by clear -et bound; lra.
Qed.
End FailurePassage.
