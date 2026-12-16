(** OpenAI (2026), Lemma 2.7 and Proposition 8.4.
    A configuration of normal heights, with repetitions. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalList.
Variables (R : realType) (k Q : nat).
Local Notation E := (R_n R k).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hB).
Variable qp : (0 < Q)%N.
Variable a : 'I_Q -> E.

(** Source for [aer_list_distance]: blueprint lt:new-working-chart,
    distance to the finite set of values of a configuration. *)
Definition aer_list_distance (x : E) :=
  N (x - a [arg min_(j < Ordinal qp | xpredT j) N (x-a j)]%O).

(** Source for [aer_list_nearest]: blueprint lt:config,
    eq:lt:config-moment. Retain the index of a nearest entry. *)
Lemma aer_list_nearest (x : E) :
  exists j, aer_list_distance x = N (x-a j) /\
    forall i, aer_list_distance x <= N (x-a i).
Proof.
rewrite /aer_list_distance.
have [j _ nearest] := @arg_minP _ _ [the finType of 'I_Q] (Ordinal qp)
  xpredT (fun i => N (x-a i)) isT.
by exists j; split=> // i; exact: nearest i isT.
Qed.

(** Source for [aer_list_height]: blueprint in:finish,
    eq:in:highermoment. Add the length of one nearest entry. *)
Lemma aer_list_height (x : E) :
  exists j, N x <= N (a j)+aer_list_distance x.
Proof.
have [j [at_j _]] := aer_list_nearest x.
exists j; rewrite at_j.
by have h := inner_norm_triangle hB (a j) (x-a j); rewrite addrC subrK in h.
Qed.

(** Source for [aer_list_matched]: blueprint in:finish,
    paragraph preceding eq:in:highermoment. *)
Lemma aer_list_matched (x : E) (j : 'I_Q) (e : R) :
  N (a j-x) <= e -> N (a j) <= N x+e.
Proof.
move=> near.
have h := inner_norm_triangle hB x (a j-x); rewrite addrC subrK in h.
exact (le_trans h (lerD (lexx _) near)).
Qed.

End NormalList.
