(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    A uniformly Cauchy sequence of classical approximants has
    a continuous limit on the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP RealMetricBackground RealMetricCompleteness CompleteMetricUP
  NormClassOneUP NormUniformLimitClassZero.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyUniformLimit.
Variables (R : realType) (X : lmodType R).
Variable NX : X -> R.
Variable U : set X.
Local Notation M := (real_line_metric R).
Local Notation NS := (fun z : R^o => `|z|).

Lemma gt_7_26_uniform_cauchy_class_zero_limit (f : nat -> X -> R^o) :
  (forall n, norm_class_zero NX NS U (f n)) ->
  (forall e : R, 0 < e -> exists j, forall n m,
    (j <= n)%N -> (j <= m)%N -> forall x, U x -> `|f n x-f m x| < e) ->
  exists h : X -> R^o, norm_class_zero NX NS U h /\
    forall e : R, 0 < e -> exists j, forall n, (j <= n)%N ->
      forall x, U x -> `|f n x-h x| < e.
Proof.
move=> hf hC.
have hPoint x : exists b : M, U x -> (fun n => (f n x : M)) @ \oo --> b.
  case: (pselect (U x))=> hx; last by exists 0; contradiction.
  pose s j := (f j x : M).
  have hCau : cauchy (s @ \oo).
    apply/(cauchyP (s @ \oo))=> e he.
    have [j hj] := hC e he.
    exists (s j), j.
    - exact: Logic.I.
    move=> i hi.
    rewrite ballEmdist /= real_line_metric_distanceE /s.
    exact: (hj j i (leqnn j) hi x hx).
  have [b hb] := @real_line_metric_complete R (s @ \oo) _ hCau.
  by exists b.
have [h hH] := choice hPoint.
have hUniform e : 0 < e -> exists j, forall n, (j <= n)%N ->
    forall x, U x -> `|f n x-h x| < e.
  move=> he.
  have he2 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
  have [j hj] := hC (e/2) he2.
  exists j=> n hn x hx.
  have ht := hH x hx.
  have hBalls : eventually (fun i => ball (h x) (e/2) (f i x)).
    exact: ((@cvg_ballP R [the pseudoMetricType R of M] nat eventually
      (@filter_filter nat eventually eventually_filter) (fun n => (f n x : M)) (h x)).1 ht (e/2) he2).
  rewrite /eventually /filter_from in hBalls.
  move: hBalls=> [m _ hm].
  pose i := maxn j m.
  have hNear := hm i (leq_maxr _ _).
  rewrite ballEmdist /= real_line_metric_distanceE distrC in hNear.
  have hFar := hj n i hn (leq_maxl _ _) x hx.
  have hSplit : f n x-h x = (f n x-f i x)+(f i x-h x).
    by rewrite addrA subrK.
  rewrite hSplit; apply: le_lt_trans (ler_normD _ _) _.
  by rewrite (splitr e); exact: ltrD hFar hNear.
exists (fun x => (h x : R^o)); split=> //.
exact: (@norm_uniform_limit_class_zero R X R^o NX NS (@scalar_absolute_value_norm R) U
  f (fun x => (h x : R^o)) hf hUniform).
Qed.
End MorreyUniformLimit.
