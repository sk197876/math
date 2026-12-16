(** OpenAI (2026), Lemma 7.1. Uniform convergence on the initial family. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import MetricClosedBalls FiniteSeparatedMetricNetUP
  RealMetricBackground.
From OpenAI2026aer Require Import FitInitialMassNet FitInitialMassUniform.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassComparison.
Variables (R : realType) (X : metricType R) (K : set X) (x0 : X).
Local Notation test := (@aer_fit_initial_test R X K).
Variables (V : R -> (X -> R) -> R) (L : (X -> R) -> R).

(** Source for [aer_fit_initial_uniform]: blueprint ce:fit.
    Only the finite approximants require a uniform scale.
    For the limit integral of an arbitrary test use an
    auxiliary scale which may depend on that test. *)
Theorem aer_fit_initial_uniform (C t M : R) :
  compact K -> 0 < C -> 0 < t -> 0 < M ->
  (forall f, test f -> forall e, 0 < e -> exists r, 0 < r /\
    forall s, 0 < s <= r -> `|V s f-L f| <= e) ->
  (forall s, 0 < s <= t -> forall f g, test f -> test g ->
    forall e, 0 < e -> (forall x, `|f x-g x| <= e) -> `|V s f-V s g| <= e*C) ->
  exists r, 0 < r <= t /\ forall s, 0 < s <= r ->
    forall f, test f -> `|V s f-L f| <= M.
Proof.
move=> ck cp tp mp pointwise bound.
pose d := M/4/C/4.
have dp : 0 < d by rewrite /d !divr_gt0 ?ltr0n.
have eqn : 4*d*C = M/4 by rewrite /d [4*_]mulrC !divfK ?gt_eqF ?ltr0n.
have [J [g [valid covers]]] := @aer_fit_initial_net R X K x0 d ck dp.
have pos : 0 < M/8 by rewrite divr_gt0 // ltr0n.
pose P := fun (i : J) s => `|V s (g i)-L (g i)| <= M/8.
have [r [rr all]] := @aer_fit_initial_common R J P t tp
  (fun i => pointwise (g i) (valid i) (M/8) pos).
exists r; split=> // s ss f ok.
have [i approx] := covers f ok.
have [r0 [pp close]] := pointwise f ok (M/8) pos.
pose u := Num.min r0 r.
have uu : 0 < u <= r by rewrite /u lt_min pp (andP rr).1 ge_min lexx orbT.
have u0 : 0 < u <= r0 by rewrite /u lt_min pp (andP rr).1 ge_min lexx.
have price (v : R) (vv : 0 < v <= r) : `|V v f-V v (g i)| <= M/4.
  have vt := introT andP (conj (andP vv).1 (le_trans (andP vv).2 (andP rr).2)).
  have raw := bound v vt f (g i) ok (valid i) (4*d) (mulr_gt0 (ltr0n R 4) dp) approx.
  by rewrite eqn in raw.
exact (aer_fit_initial_triangle mp (price s ss) (price u uu)
  (all s ss i) (all u uu i) (close u u0)).
Qed.
End FitInitialMassComparison.
