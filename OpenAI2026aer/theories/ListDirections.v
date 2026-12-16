(** OpenAI (2026), Lemma 2.7. Preserve joint multiplicities
    by choosing a direction for all pairs of entries. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets functions reals ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import NormalList.
From OpenAI2026aer Require Import SeparateDirections ListMatching.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ListDirections.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation H := (Hom E R^o).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hB).
Variable Q : nat.
Local Notation listQ := ('I_Q -> E)%type.

(** Source for [aer_list_directions]: blueprint lt:config,
    joint multiplicities. Scalar permutations can depend on
    the direction. One of them matches the vector lists. *)
Theorem aer_list_directions :
  exists (d : nat) (p : 'I_d -> H) (L K : R),
    [ /\ 0 < L, 0 < K, (forall i x, `|p i x| <= L*N x) &
    forall (a b : listQ) (e : R),
      (forall i, exists q : 'S_Q, forall j, `|p i (a j)-p i (b (q j))| <= e) ->
      aer_matches a b (K*e) ].
Proof.
pose J := [the finType of ('I_Q * 'I_Q)%type].
have [d [p [L [K [lp kp high low]]]]] := @aer_separate_directions R k J.
exists d,p,L,K; split=> // a b e close.
have [i sep] := low (fun j => a j.1-b j.2).
have [q good] := close i.
exists q=> j.
apply: (le_trans (sep (j,q j)))=> /=.
rewrite -hom_as_linearE linearB !hom_as_linearE.
exact (ler_wpM2l (ltW kp) (good j)).
Qed.
End ListDirections.
