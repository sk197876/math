(** OpenAI (2026), Lemma 7.2. Absolute errors and an additive perturbation of the height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailureDifferentials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureMoments.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).

Variables (m e A H N W dA dH : R).

(** Source for [aer_failure_moments]: blueprint eq:ce:limitidentities.
    The quantities dA and dH are logarithmic derivatives
    with respect to the radius. The inequality for the flux
    is the Schwarz inequality in the normal test. *)
Record aer_failure_moments : Prop := {
  aer_failure_dim : 0 <= m;
  aer_failure_height_nonnegative : 0 <= H;
  aer_failure_energy : 0 <= N;
  aer_failure_radial : 0 <= W;
  aer_failure_signed : 2* A <= N+e;
  aer_failure_normal : exists F, F^+2 <= W* H /\ N <= F+e;
  aer_failure_horizontal_test : 2* A-N+W-e <= dA;
  aer_failure_height_test : -m* H <= dH <= 2* N+e
}.

Variables (u t : R).
Local Notation h := (H+t).

(** Source for [aer_failure_normal_regularised]: blueprint
    eq:ce:limitidentities. Increasing H only enlarges
    the upper bound for the square of the flux. *)
Lemma aer_failure_normal_regularised F :
    0 <= H -> 0 <= W -> 0 < t ->
    F^+2 <= W* H -> F/h <= Num.sqrt (W/h).
Proof.
move=> hn wn tp bound.
have hp : 0 < h by lra.
apply: (le_trans (ler_norm _)).
rewrite -sqrtr_sqr; apply: ler_wsqrtr.
have le := le_trans bound (ler_wpM2l wn (ltac:(by lra) : H <= h)).
have eqn : W/h = W* h/h^+2 by field; rewrite (gt_eqF hp).
by rewrite eqn exprMn exprVn ler_pM2r // invr_gt0 exprn_gt0.
Qed.

(** Source for [aer_failure_regularised]: blueprint eq:ce:limitfrequency.
    Put the same positive constant in both denominators.
    An absolute error at most u times that constant suffices
    even on intervals where the unperturbed height vanishes. *)
Theorem aer_failure_regularised :
    aer_failure_moments -> 0 <= u <= 1/100 -> 0 < t -> e <= u* t ->
    aer_failure_differentials m u (A/h) (N/h) (Num.sqrt (W/h)) (dA/h) (dH/h).
Proof.
move=> [mn hn nn wn signed [F [schwarz normal]] horiz /andP[lo hi]]
  us tp et.
have hp : 0 < h by lra.
have ep : e/h <= u.
  rewrite ler_pdivrMr //.
  exact (le_trans et (ler_wpM2l (andP us).1 (ltac:(by lra) : t <= h))).
have inv : 0 <= h^-1 by rewrite invr_ge0 ltW.
have fw := aer_failure_normal_regularised hn wn tp schwarz.
have wh : 0 <= W/h := mulr_ge0 wn inv.
constructor=> //.
- exact (mulr_ge0 nn inv).
- exact: sqrtr_ge0.
- have := ler_wpM2r inv signed; lra.
- have := ler_wpM2r inv normal; lra.
- rewrite sqr_sqrtr //; have := ler_wpM2r inv horiz; lra.
apply/andP; split.
- rewrite ler_pdivlMr //; have := mulr_ge0 mn (ltW tp); lra.
have := ler_wpM2r inv hi; lra.
Qed.
End FailureMoments.
