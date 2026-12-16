(** Kolasiński, Lemma 10.13(1). The bound on successive
    comparison jets gives limits of the jets at the origin and
    the stated error bound at each dyadic radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP NormGeometricIncrementLimit
  NormGeometricLimitError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicJetLimits.
Variables (R : realType) (Y : lmodType R) (N : Y -> R) (hN : is_real_norm N).
Local Notation X := (real_norm_metric_space hN).
Variable u : nat -> Y.
Variables (r M : R) (k j : nat).
Local Notation s b := (((2:R)^-1)^+b*r).
Local Notation p := (k.+2-j)%N.

Theorem mk2_10_13_comparison_dyadic_jet_limit :
  is_complete_metric_space [the metricType R of X] ->
  (j <= k.+1)%N -> 0 < r -> 0 <= M ->
  (forall b, (s b)^+j*N (u b.+1-u b) <= M*(s b)^+k.+2) ->
  exists v : X, (fun b => (u b:X)) @ \oo --> v /\
    forall b, N (u b-v) <= 2*M*(s b)^+p.
Proof.
move=> complete deg r0 M0 increment.
have two0 : 0 < (2:R) := ltr0n R 2.
have half0 : 0 < (2:R)^-1 by rewrite invr_gt0.
have half1 : (2:R)^-1 < 1.
  by rewrite -[ltRHS]invr1 (@ltf_pV2 R _ _ two0 ltr01) ltr1n.
have p0 : (0 < p)%N by rewrite subn_gt0 ltnS.
have s0 b : 0 < s b := mulr_gt0 (exprn_gt0 b half0) r0.
pose c := ((2:R)^-1)^+p.
pose a := M*r^+p.
have c0 : 0 < c := exprn_gt0 p half0.
have c_half : c <= (2:R)^-1.
  have root_power : c = (2:R)^-1*((2:R)^-1)^+p.-1 by rewrite /c -{1}(prednK p0) exprS.
  have bound := ler_wpM2l (ltW half0) (exprn_ile1 p.-1 (ltW half0) (ltW half1)).
  by rewrite mulr1 -root_power in bound.
have c_range : 0 < c < 1 by rewrite c0 (le_lt_trans c_half half1).
have a0 : 0 <= a := mulr_ge0 M0 (exprn_ge0 p (ltW r0)).
have rescale b : M*(s b)^+p = c^+b*a.
  rewrite /c /a exprMn -!exprM mulnC.
  ring.
have unscaled b : N (u b.+1-u b) <= c^+b*a.
  have degrees : (j+p)%N = k.+2 by rewrite addnC subnK //; exact: leq_trans deg (leqnSn _).
  have factored : M*(s b)^+k.+2 = (s b)^+j*(M*(s b)^+p).
    rewrite -{1}degrees exprD; ring.
  by move: (increment b); rewrite factored (ler_pM2l (exprn_gt0 j (s0 b))) rescale.
have [v limit] := @norm_geometric_increments_converge R Y N hN complete u c a c_range a0 unscaled.
exists v; split; first exact limit.
move=> b; have est := @norm_geometric_increments_limit_error R Y N hN u v c a c_range a0 unscaled limit b.
rewrite (real_seminorm_subtract hN.1) -rescale in est.
apply: le_trans est _.
have den0 : 0 < 1-c by rewrite subr_gt0 (andP c_range).2.
rewrite ler_pdivrMr //.
have inv_bound : 1 <= 2*(1-c).
  have lower : (2:R)^-1 <= 1-c.
    have half_complement : 1-(2:R)^-1 = (2:R)^-1.
      by field.
    by rewrite -{1}half_complement lerD2l lerN2.
  by have bound := ler_wpM2l (ler0n R 2) lower; rewrite mulfV ?gt_eqF in bound.
have regroup : 2*M*(s b)^+p*(1-c) = (M*(s b)^+p)*(2*(1-c)) by ring.
rewrite regroup.
have full := ler_wpM2l (mulr_ge0 M0 (exprn_ge0 p (ltW (s0 b)))) inv_bound.
by rewrite mulr1 in full.
Qed.

End ComparisonDyadicJetLimits.
