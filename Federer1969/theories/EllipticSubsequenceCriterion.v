(** Federer (1969), 5.2.2, p. 533. A unique limit
    for convergent subsequences gives convergence of the full
    sequence when every subsequence has a convergent further
    subsequence. *)
From mathcomp Require Import all_boot all_algebra boolp classical_sets topology.
From Federer Require Import CauchyIndexSelectionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [elliptic_eventual_subsequence_criterion]: supporting
    the final full-sequence conclusion of Federer 5.2.2, p. 533.
    Apply it to the uniform error on each compact set. *)
Lemma elliptic_eventual_subsequence_criterion (P : set nat) :
  (forall s : nat -> nat, (forall i, (s i < s i.+1)%N) ->
    exists t : nat -> nat, (forall i, (t i < t i.+1)%N) /\
      eventually [set i | P (s (t i))]) ->
  eventually P.
Proof.
move=> hChoose.
case: (pselect (eventually P))=> // hNot.
have hBad n : exists i, (n <= i)%N /\ ~ P i.
  case: (pselect (exists i, (n <= i)%N /\ ~ P i))=> // hNo.
  exfalso; apply: hNot.
  exists n=> // i hi.
  case: (pselect (P i))=> // hn.
  exfalso; apply: hNo; exists i; by split.
have [pick hpick] := choice hBad.
pose s := fix s i := match i with
  | O => pick 0%N
  | j.+1 => pick (s j).+1
  end.
have hs i : (s i < s i.+1)%N := (hpick (s i).+1).1.
have hMiss i : ~ P (s i).
  case: i=> [|i]; [exact: (hpick 0%N).2|exact: (hpick (s i).+1).2].
have [t [_ [n _ hn]]] := hChoose s hs.
exfalso; exact: (hMiss (t n) (hn n (leqnn _))).
Qed.
