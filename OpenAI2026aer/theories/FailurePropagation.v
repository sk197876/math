(** OpenAI (2026), Lemma 7.2. Propagation across an annulus. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailurePath FailurePrecision FailureGrowth
  FailureHeightComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailurePropagation.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).

Variables (m K U v : R).
Local Notation path := (@aer_failure_path R m).

(** Source for [aer_failure_propagate]: blueprint eq:ce:limitfrequency.
    If the outer height is large then either the inner
    height is large or the negative mass error on the inner
    ball is large. Both are estimated on a slightly larger ball. *)
Theorem aer_failure_propagate :
    0 <= m -> 1 <= K -> 0 <= U -> 0 < v ->
    exists d, 0 < d /\ forall (a b e t : R) (A H : R -> R),
      0 < a -> a <= b -> b <= K* a ->
      0 < t -> e <= d* t -> A b <= U* t -> v* t <= H b ->
      (forall x, a <= x <= b -> path e A H x) ->
      d* t <= H a \/ d* t <= -A a.
Proof.
move=> mn k1 un vp.
pose C := 1+U/v.
have c1 : 1 <= C by rewrite /C lerDl divr_ge0 // ltW.
have [u [/andP[up small] pay]] := aer_failure_precision_choice c1 k1.
pose Z := @aer_failure_height_price R m C K.
have zp : 0 < Z := real_exponential_positive laws _.
have [d [f [dp /andP[fp fd] fu low]]] := aer_failure_allowance up zp vp.
exists f; split=> // a b e t A H ap ab bk tp et last high tests.
case: (leP (f* t) (H a))=> [ok|tiny]; first by left.
right; rewrite leNgt; apply/negP=> small0.
have paid := le_trans et (ler_wpM2r (ltW tp) fu).
rewrite -mulrA in paid.
have le := ler_wpM2r (ltW tp) fd.
have start : -(d* t) <= A a by clear -le small0; lra.
have upper : A b <= C* H b.
  have cn := le_trans ler01 c1.
  have ge := ler_wpM2l cn high.
  have eqn : C*(v* t) = v* t+U* t by rewrite /C; field; rewrite (gt_eqF vp).
  have pos := mulr_gt0 vp tp.
  rewrite eqn in ge; clear -ge pos last; lra.
have su : 0 <= u <= 1/100 by rewrite (ltW up) small.
have bound := @aer_failure_growth R m u e (d* t) A H a b C K mn ap ab c1 bk
  su pay (mulr_gt0 dp tp) paid start upper tests.
have inner : H a+d* t <= (d+d)* t by rewrite mulrDl; clear -le tiny; lra.
have out : Z*(d+d)* t < v* t by rewrite (ltr_pM2r tp).
have outer := lt_le_trans out high.
rewrite -mulrA in outer.
have close := le_lt_trans (ler_wpM2l (ltW zp) inner) outer.
by move: close; rewrite ltNge bound.
Qed.
End FailurePropagation.
