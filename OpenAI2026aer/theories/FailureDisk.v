(** OpenAI (2026), Lemma 7.2. Propagation from the point of failure to any inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailurePassage FailureChain DescentExponent.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerConvex InnerMidpointParallelogram InnerClosedBallConvex MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureDisk.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variable j : nat.
Local Notation ip := (@euclidean_inner_productP R j).
Local Notation Y := (inner_metric_space ip).
Local Notation N := (inner_norm ip).
Variables (m K U : R).
Local Notation pass := (@aer_failure_passage R m K U).

Local Notation ball := (@metric_closed_ball R Y).

(** Source for [aer_failure_disk]: blueprint ce:failed,
    after eq:ce:limitfrequency. Take the closed disk of
    radius 66 in the coordinates of the fitting ball. Both
    the displaced point of failure and every requested
    centre lie in this disk. *)
Theorem aer_failure_disk (v rho : R) :
    0 <= m -> 1 <= K -> 1 <= U -> 0 < v -> 0 < rho ->
    exists d, 0 < d /\ forall y ell Z e t,
      0 < ell -> 0 < t -> e <= d* t ->
      @aer_failure_link R j m K U (ball y (66* ell)) Z (rho* ell) e t ->
      (exists x, ball y (66* ell) x /\ v* t <= Z x) ->
      forall w, ball y (30* ell) w -> d* t <= Z w.
Proof.
move=> mn k1 u1 vp rp.
have [i hi] := @aer_level_terminal R 132 rho rp.
have [d [dp chain]] := @aer_failure_chain R j m K U i mn k1 u1 v vp.
exists d; split=> // y ell Z e t ep tp small link [x [cx large]] w cw.
have sub : ball y (66* ell) w.
  by move: cw; rewrite /metric_closed_ball /= => le; lra.
have dist : mdist x w <= 2^+i*(rho* ell).
  have le := metric_triangle x y w.
  rewrite (metric_sym x y) in le.
  have price := ler_wpM2r (ltW ep) hi.
  move: cx sub; rewrite /metric_closed_ball /= => lx lw.
  by rewrite mulrA; clear -le price lx lw; lra.
have convex := @inner_metric_closed_ball_convex R (R_n R j)
  (@euclidean_inner_product R j) ip y (66* ell).
exact (chain _ _ _ _ _ convex tp small link _ _ cx sub dist large).
Qed.
End FailureDisk.
