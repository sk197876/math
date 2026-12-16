(** OpenAI (2026), Lemma 7.2. Propagation through a convex set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailurePassage DescentExponent.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerConvex InnerMidpointParallelogram InnerClosedBallConvex MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChain.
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

(** Source for [aer_failure_link]: blueprint ce:failed,
    the propagation following eq:ce:limitfrequency.
    The number t and the error bound are common to all
    centres. The radii may depend on the pair of centres. *)
Definition aer_failure_link (S : set Y) (Z : Y -> R) (r e t : R) :=
  forall x y, S x -> S y -> mdist x y <= r -> pass e t (Z x) (Z y).

(** Source for [aer_failure_chain]: blueprint ce:failed.
    Bisect the interval between the two centres. Make the
    permissible error small enough for both halves before
    choosing the fitting disk. *)
Theorem aer_failure_chain (i : nat) :
    0 <= m -> 1 <= K -> 1 <= U ->
    forall v, 0 < v -> exists d, 0 < d /\
      forall S Z r e t, is_inner_convex S -> 0 < t -> e <= d* t ->
        aer_failure_link S Z r e t ->
        forall x y, S x -> S y -> mdist x y <= 2^+i* r -> v* t <= Z x -> d* t <= Z y.
Proof.
move=> mn k1 u1.
elim: i=> [|i ih] v vp.
- have [d [dp next]] := @aer_failure_next R m K U v mn k1 u1 vp.
  exists d; split=> // S Z r e t _ tp small link x y sx sy.
  rewrite expr0 mul1r => close big.
  exact (next e t (Z x) (Z y) tp small big (link _ _ sx sy close)).
have [c [cp one]] := ih v vp.
have [d [dp two]] := ih c cp.
exists (Num.min c d); split; first by rewrite lt_min cp dp.
move=> S Z r e t convex tp small link x y sx sy near big.
pose z := (2:R)^-1*:(x+y).
have sz : S z := inner_convex_midpoint convex sx sy.
have xz : 2* mdist x z = mdist x y.
  have eqn := congr1 N (@inner_midpoint_sum R _ x x y).
  by rewrite /z !inner_metric_distanceE inner_normZ normr_nat subrr add0r in eqn *.
have zy : 2* mdist z y = mdist x y.
  rewrite metric_sym.
  have eqn := congr1 N (@inner_midpoint_sum R _ y x y).
  rewrite /z !inner_metric_distanceE inner_normZ normr_nat subrr addr0 in eqn *.
  by rewrite -[y-x]opprB inner_normN in eqn.
rewrite exprS -mulrA in near.
have left : mdist x z <= 2^+i* r by rewrite -(ler_pM2l (ltr0n R 2)) xz.
have right : mdist z y <= 2^+i* r by rewrite -(ler_pM2l (ltr0n R 2)) zy.
have mc : Num.min c d <= c by rewrite ge_min lexx.
have md : Num.min c d <= d by rewrite ge_min lexx orbT.
have st := le_trans small (ler_wpM2r (ltW tp) mc).
have sd := le_trans small (ler_wpM2r (ltW tp) md).
have h := one _ _ _ _ _ convex tp st link _ _ sx sz left big.
exact (le_trans (ler_wpM2r (ltW tp) md) (two _ _ _ _ _ convex tp sd link _ _ sz sy right h)).
Qed.
End FailureChain.
