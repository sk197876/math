(** OpenAI (2026), Lemma 2.7. Repeat each point of a finite
    fibre according to its multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ListEnumeration.
Variables (R : realType) (X : choiceType) (B : set X) (q : X -> nat).
Hypotheses (finite : finite_set B) (positive : forall x, B x -> (0 < q x)%N).
Local Notation F := (fset_set B).
Local Notation I := (F : Type).
Local Notation J := [the finType of {i : I & 'I_(q (val i))}].
Local Notation pt z := (val (tag (z : J))).

(** Source for [aer_list_card]: blueprint lt:new-working-chart
    and lt:config. Label the copies over each point by the
    integers strictly below the multiplicity. *)
Lemma aer_list_card :
  #|J| = (\sum_(x <- F) q x)%N.
Proof.
rewrite big_seq_fsetE.
have eq : (\sum_(i : I) q (val i))%N = (\sum_(i : I) \sum_(j < q (val i)) 1)%N.
  by apply: eq_bigr=> i _; rewrite sum1_card card_ord.
by rewrite eq sig_big_dep /= sum1_card.
Qed.

(** Source for [aer_list_sum]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The enumeration is the
    same for every test of the height. *)
Lemma aer_list_sum (f : X -> R) :
  \sum_(j : J) f (pt j) = \sum_(x <- F) (q x)%:R*f x.
Proof.
rewrite big_seq_fsetE.
transitivity (\sum_(i : I) \sum_(j < q (val i)) f (val i)).
- by rewrite sig_big_dep.
by apply: eq_bigr=> i _; rewrite sumr_const card_ord mulr_natl.
Qed.
(** Source for [aer_list_enumeration]: blueprint lt:new-working-chart
    and lt:config. The list includes every point, and summing a
    function on its entries gives the sum with multiplicities. *)
Theorem aer_list_enumeration (Q : nat) :
  (\sum_(x <- F) q x)%N = Q ->
  exists a : 'I_Q -> X, [ /\ (forall j, B (a j)),
    (forall x, B x -> exists j, a j = x) &
    forall f : X -> R, \sum_j f (a j) = \sum_(x <- F) (q x)%:R*f x ].
Proof.
rewrite -aer_list_card=> <-.
exists (fun j => pt (enum_val j)); split.
- move=> j; rewrite -{1}(fset_setK finite).
  exact: valP.
- move=> x bx; have fx : x \in F.
    by move: bx; rewrite -{1}(fset_setK finite).
  pose i : I := Sub x fx.
  have ip : (0 < q (val i))%N by rewrite /i SubK; exact: positive.
  exists (enum_rank (@Tagged I i (fun j => 'I_(q (val j))) (Ordinal ip))).
  by rewrite enum_rankK.
move=> f; rewrite -aer_list_sum.
exact: esym (big_enum_val (A:=predT) (fun j : J => f (pt j))).
Qed.
End ListEnumeration.
