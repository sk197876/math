(** OpenAI (2026), Lemma 2.7. Sum the indicator tests of
    the area formula with nonnegative coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import NonnegativeSumExtendedScale NonnegativeSumProduct.
From OpenAI2026aer Require Import FibreEntries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section FibreSeries.
Variables (R : realType) (X : choiceType) (w : X -> R) (C : nat -> set X).
Variable a : nat -> \bar R.
Hypothesis an : forall j, 0 <= a j.
Hypothesis series : forall x, nonnegative_sum [set: nat]
  (fun j => if x \in C j then a j else 0) = (w x)%:E.

(** Source for [aer_weight_digit]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Sum the restricted terms
    before integration. *)
Lemma aer_weight_digit (x : X) (p : \bar R) :
  0 <= p -> nonnegative_sum [set: nat]
    (fun j => a j * (if x \in C j then p else 0)) = (w x)%:E * p.
Proof.
move=> pn; rewrite -(series x) [RHS]muleC -nonnegative_sum_extended_scale //.
- apply: nonnegative_sum_ext=> j _.
  by case: ifP=> _; [rewrite muleC|rewrite !mule0].
by move=> j _; case: ifP=> // _; exact: an.
Qed.

(** Source for [aer_weighted_series]: blueprint lt:config.
    Interchange the summation over the spatial fibre and
    the summation over the restrictions. *)
Theorem aer_weighted_series (B : set X) (d : X -> \bar R) :
  (forall x, B x -> 0 <= d x) ->
  nonnegative_sum [set: nat] (fun j => a j *
    nonnegative_sum B (fun x => if x \in C j then d x else 0)) =
    aer_weighted_count B d w.
Proof.
move=> dn.
pose F (z : nat * X) := a z.1 * (if z.2 \in C z.1 then d z.2 else 0).
have pos z : ([set: nat] `*` B) z -> 0 <= F z.
  move=> [_ bz]; apply: mule_ge0 (an _) _; by case: ifP=> // _; exact: dn.
transitivity (nonnegative_sum ([set: nat] `*` B) F).
- rewrite (nonnegative_sum_product_first pos).
  apply: nonnegative_sum_ext=> j _.
  rewrite /F /= nonnegative_sum_extended_scale //.
  by move=> x bx; case: ifP=> // _; exact: dn.
rewrite (nonnegative_sum_product_second pos).
apply: nonnegative_sum_ext=> x bx; exact (aer_weight_digit x (dn _ bx)).
Qed.
End FibreSeries.
