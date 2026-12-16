(** OpenAI (2026), proof of Proposition 4.3.
    A contact on a remote vertical side places a whole
    ball in the event of the chosen thresholds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct.
From OpenAI2026aer Require Import ContactCell ContactDomain.
From Federer Require Import MetricClosedBalls.
From OpenAI2026aer Require Import ContactMesh ContactEvent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Remote.
Variable R : realType.
Variable X : metricType R.
Variable k : nat.
Local Notation line := (real_line_metric R).
Local Notation I := [the finType of 'I_k].
Variables a : R.
Variable t : 'I_k -> R.
Variable q : 'I_k -> X -> line.
Variable b : 'I_k -> R.
Local Notation D := (@aer_contact_mesh R X I a t q b).
Local Notation K := (@aer_contact_boundary R X D).
Hypothesis cq : forall i, continuous (q i).
Hypothesis desc : forall i j : 'I_k, (j < i)%N -> t i < t j.
Hypothesis low : forall i, 1 <= b i.
Variable x : X.
Variables s L : R.
Hypothesis bd : K (x,s).
Hypothesis above : a < s.
Hypothesis wide : s <= L*s.
Hypothesis exclude : forall i, s <= t i <= L*s -> q i x < 1.

(** Source for [aer_contact_remote]: blueprint eq:ct:remote-side.
    Once the bottom and nearby obstructions have been
    excluded, equality holds at some larger scale. Every
    strictly larger scale obeys its own continuation test. *)
Theorem aer_contact_remote :
    exists i, L*s < t i /\ q i x = b i /\
      forall j : 'I_k, (j < i)%N -> q j x <= b j.
Proof.
have far i (si : s <= t i) (hit : b i <= q i x) : L*s < t i.
  rewrite ltNge; apply/negP=> near.
  by have := @exclude i (introT andP (conj si near)); have := low i; lra.
have [i [[eq hit]|[si eq]]] :=
  @aer_contact_mesh_obstruction R X I a t q b cq x s bd above.
- have := far i (ltac:(by rewrite eq)) hit; by rewrite eq ltNge wide.
have fi := far i (ltW si) (ltac:(by rewrite eq)).
exists i; split=> //; split=> // j ji.
exact (bd.1.2 j (lt_trans si (@desc i j ji))).
Qed.

Variable delta : R.
Local Notation event := (@aer_contact_event R X k q delta b).
Local Notation ball := (@metric_closed_ball R X x).

(** Source for [aer_contact_charged_tests]: blueprint
    eq:ct:charged-tests and eq:ct:threshold-event.
    The band at equality and all preceding tests apply
    on the entire original ball. *)
Theorem aer_contact_charged_tests (radius : R) :
    (forall i, L*s < t i -> forall y, ball radius y ->
      `|q i y-q i x| <= delta) ->
    ball radius `<=` event.
Proof.
move=> osc y hy.
have [i [fi [eq tests]]] := aer_contact_remote.
exists i; split; first by rewrite -eq; exact (osc i fi y hy).
move=> j ji.
have hj := tests j ji.
have le := osc j (lt_trans fi (@desc i j ji)) y hy.
by move: le; rewrite ler_norml=> /andP[_ hi]; lra.
Qed.

(** Source for [aer_contact_charged_ball]: blueprint eq:ct:q-gradient.
    The bound on variations at test scale t is proportional
    to the ratio of the displacement to t. *)
Theorem aer_contact_charged_ball (A J : R) :
    0 < s -> 0 <= A -> 0 <= delta -> A*J <= delta*L ->
    (forall i, L*s < t i -> forall y, ball (J*s) y ->
      `|q i y-q i x| <= A*mdist x y / t i) ->
    ball (J*s) `<=` event.
Proof.
move=> sp ap dp room lip.
apply: (@aer_contact_charged_tests (J*s))=> i far y hy.
apply: (le_trans (lip i far y hy)).
rewrite ler_pdivrMr; last exact (lt_trans (lt_le_trans sp wide) far).
apply: (le_trans (ler_wpM2l ap hy)).
rewrite mulrA; apply: (le_trans (ler_wpM2r (ltW sp) room)).
by rewrite -mulrA; exact (ler_wpM2l dp (ltW far)).
Qed.
End Remote.
