(** OpenAI (2026), Lemma 5.5. One new band at each merger. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSchedule.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).


Variables (Q : nat) (B : nat -> R) (v e : R) (a : line -> line).
Local Notation path := (fun t => v <= t <= e).
Hypotheses (ca : forall t, path t -> {for t, continuous a})
  (pos : forall i, (i <= Q)%N -> 0 < B i)
  (wide : forall i, (i < Q)%N -> 2*B i < B i.+1)
  (top : forall i, (i <= Q)%N -> 2*B i <= a e).

(** Source for [aer_excess_schedule_interval]: blueprint ex:bands.
    The upper endpoint is the first time at level 2B.
    A merger before that time has level at most 2B
    even if it precedes the last hit of B. *)
Lemma aer_excess_schedule_interval i l :
    (i <= Q)%N -> path l -> a l <= B i ->
    exists u r, [ /\ l <= u < r, r <= e, a u = B i, a r = 2*B i &
      (forall t, l <= t <= r -> a t <= 2*B i) /\
      (forall t, u <= t <= r -> B i <= a t) ].
Proof.
move=> iq /andP[vl le] low.
have cf t (it : l <= t <= e) := @ca t
  (introT andP (conj (le_trans vl (andP it).1) (andP it).2)).
have gap : B i < 2*B i by have := @pos i iq; lra.
have [r [/andP[lr re] hit before]] :=
  aer_excess_first_crossing le cf (le_lt_trans low gap) (@top i iq).
have [u [ur first after]] := aer_excess_last_crossing (ltW lr)
  (fun t it => cf t (introT andP (conj (andP it).1 (le_trans (andP it).2 re))))
  low (ltac:(by rewrite hit)).
exists u,r; split=> //; split.
- move=> t /andP[lt0 tr]; case: (eqVneq t r)=> [->|ne]; first by rewrite hit.
  by apply: ltW; apply: before; rewrite lt0 lt_neqAle ne tr.
move=> t /andP[ut tr]; case: (eqVneq u t)=> [<-|ne]; first by rewrite first.
by apply: ltW; apply: after; rewrite lt_neqAle ne ut tr.
Qed.

Variables (W : Type) (count : W -> nat) (good : W -> R -> R -> Prop)
  (cap : nat -> R) (out : nat -> Prop).
Hypothesis stage :
  forall i w b l u r, (i <= Q)%N -> (0 < count w)%N ->
    good w b l -> b <= cap i -> path l ->
    l <= u < r -> r <= e -> a u = B i -> a r = 2*B i ->
    (forall t, l <= t <= r -> a t <= 2*B i) ->
    (forall t, u <= t <= r -> B i <= a t) ->
    out i \/ exists w1 b1 t, [ /\ (0 < count w1 < count w)%N,
      good w1 b1 t, l <= t <= r & ((i < Q)%N -> b1 <= cap i.+1) ].

(** Source for [aer_excess_schedule]: blueprint ex:bands.
    On a merger start a new traversal with the next
    prescribed band. The number of wells remaining is
    at most the number of bands still available. *)
Theorem aer_excess_schedule :
    v <= e -> a v <= B 0%N ->
    (exists w b, [ /\ (0 < count w <= Q.+1)%N, good w b v & b <= cap 0%N ]) ->
    exists i, (i <= Q)%N /\ out i.
Proof.
move=> ve start [w [b [size ok first]]].
suff loop d i x p l : (i+d <= Q.+1)%N ->
    (0 < count x <= d)%N -> good x p l -> p <= cap i -> path l ->
    a l <= B i -> exists j, (j <= Q)%N /\ out j.
  exact (loop Q.+1 0%N w b v (leqnn _) size ok first
    (introT andP (conj (lexx _) ve)) start).
elim: d i x p l=> [|d ih] i x p l rem /andP[xp xd] valid bound at0 low.
- by have := leq_trans xp xd.
have iq : (i <= Q)%N.
  by rewrite addnS ltnS in rem; exact (leq_trans (leq_addr d i) rem).
have [u [r [ur re hit last [before after]]]] :=
  @aer_excess_schedule_interval i l iq at0 low.
case: (@stage i x p l u r iq xp valid bound at0 ur re hit last before after).
- by move=> done0; exists i.
move=> [z [p1 [t [/andP[zp zx] next /andP[lt0 tr] small]]]].
have zd : (count z <= d)%N := leq_trans zx xd.
have id0 : (i.+1+d <= Q.+1)%N by rewrite addSn -addnS.
have i1 : (i < Q)%N.
  rewrite addSn ltnS in id0.
  by apply: (leq_trans _ id0); rewrite -[i.+1]addn1 leq_add2l; exact (leq_trans zp zd).
apply: (ih i.+1 z p1 t id0 (introT andP (conj zp zd)) next (small i1)).
- by rewrite (le_trans (andP at0).1 lt0) (le_trans tr re).
exact (le_trans (before t (introT andP (conj lt0 tr))) (ltW (@wide i i1))).
Qed.
End ExcessSchedule.
