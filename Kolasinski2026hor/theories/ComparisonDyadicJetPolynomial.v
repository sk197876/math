(** Kolasiński, Lemma 10.13(1). The successive derivative bounds
    at the origin determine all coefficients of the comparison
    polynomial of degree at most k. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import Hom RealNormUP NormMetric CompleteMetricUP ContinuousMultilinearUP ContinuousMultilinearNorm
  NormHigherDifferentialUP NormTaylorRemainderBound PolynomialFunctions PolynomialRepresentations.
From MK2 Require Import ComparisonDyadicJetLimits ComparisonDyadicPolynomial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicJetPolynomial.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variables (Z : nat -> lmodType R) (ev : forall j, {ffun 'I_j -> X} -> Hom (Z j) Y) (ZN : forall j, Z j -> R).
Hypothesis hZ : forall j, is_continuous_multilinear_space NX NY (@ev j) (@ZN j).
Local Notation hZN j := (continuous_multilinear_norm_is_norm hNY (@hZ j)).
Variables (k : nat) (r M : R) (A : nat -> set X) (v : nat -> X -> Y) (D : nat -> forall j, Z j).
Local Notation s b := (((2:R)^-1)^+b*r).

Theorem mk2_10_13_comparison_polynomial_from_dyadic_derivatives :
  0 < r -> 0 <= M ->
  (forall j, (j <= k)%N -> is_complete_metric_space [the metricType R of real_norm_metric_space (hZN j)]) ->
  (forall b j, (j <= k)%N -> has_norm_higher_differential NX ev ZN (A b) (v b) j 0 (D b j)) ->
  (forall b j, (j <= k)%N -> (s b)^+j * (@ZN j (D b.+1 j-D b j)) <= M*(s b)^+k.+2) ->
  exists (J : forall j, Z j) (P : PolynomialFunction X Y),
    (polynomial_degree P <= k)%N /\
    (forall x, P x = norm_taylor_value ev (fun j (_ : X) => J j) 0 x k) /\
    forall b j, (j <= k)%N -> @ZN j (D b j-J j) <= 2*M*(s b)^+(k.+2-j).
Proof.
move=> r0 M0 complete differential delta.
have limit j : exists y : Z j, (j <= k)%N ->
    ((fun b => (D b j : real_norm_metric_space (hZN j))) @ \oo --> (y : real_norm_metric_space (hZN j))) /\
    forall b, @ZN j (D b j-y) <= 2*M*(s b)^+(k.+2-j).
  case: (boolP (j <= k)%N)=> inside; last by exists 0.
  have [y near] := @mk2_10_13_comparison_dyadic_jet_limit R (Z j) (@ZN j) (hZN j) (fun b => D b j)
    r M k j (complete j inside) (leq_trans inside (leqnSn k)) r0 M0 (fun b => delta b j inside).
  by exists y.
pose J j := projT1 (cid (limit j)).
have J_limit j := projT2 (cid (limit j)).
have symmetry := @mk2_10_13_limit_comparison_jet_symmetry R X Y NX NY Z ev ZN hZ k J
  hNX hNY (fun j => hZN j) A v.
have compatible j : (j <= k)%N -> exists F : nat -> Z j,
    (forall b, has_norm_higher_differential NX ev ZN (A b) (v b) j 0 (F b)) /\
    ((fun b => (F b : real_norm_metric_space (hZN j))) @ \oo --> (J j : real_norm_metric_space (hZN j))).
  move=> inside; exists (fun b => D b j); split.
  - by move=> b; exact: differential b j inside.
  exact: (J_limit j inside).1.
have [P [degree eval]] := @mk2_10_13_comparison_jet_polynomial R X Y NX NY Z ev ZN hZ k J (symmetry compatible).
exists J, P; split; first exact degree.
split; first exact eval.
by move=> b j inside; exact: (J_limit j inside).2.
Qed.

End ComparisonDyadicJetPolynomial.
