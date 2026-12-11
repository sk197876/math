(** Federer (1969), 5.2.2, p. 533. The subsequence selection
    preceding compact-uniform convergence uses a countable
    family of coordinates and nested subsequences. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  topology.
From Federer Require Import CauchyIndexSelectionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [diagonal_subsequence_limit]: supporting the subsequence
    selection of Federer 5.2.2, p. 533. Each successive subsequence
    preserves convergence in the earlier coordinates. *)
Theorem diagonal_subsequence_limit (Y : topologicalType) (u : nat -> nat -> Y) :
  (forall j (s : nat -> nat), (forall i, (s i < s i.+1)%N) ->
    exists p : (nat -> nat) * Y, (forall i, (p.1 i < p.1 i.+1)%N) /\
      (fun i => u j (s (p.1 i))) @ \oo --> p.2) ->
  exists s : nat -> nat, (forall i, (s i < s i.+1)%N) /\
    exists a : nat -> Y, forall j, (fun i => u j (s i)) @ \oo --> a j.
Proof.
move=> hChoose.
have hInit : forall i : nat, (id i < id i.+1)%N by move=> i; apply: ltnSn.
pose I := {s : nat -> nat | forall i, (s i < s i.+1)%N}.
pose step (j : nat) (s : I) := projT1 (cid (@hChoose j (proj1_sig s) (proj2_sig s))).
have hStep j (s : I) :
    (forall i, ((step j s).1 i < (step j s).1 i.+1)%N) /\
    (fun i => u j ((proj1_sig s) ((step j s).1 i))) @ \oo --> (step j s).2.
  exact: projT2 (cid (@hChoose j (proj1_sig s) (proj2_sig s))).
have hincr_mono (s : I) k l : (k <= l)%N -> (proj1_sig s k <= proj1_sig s l)%N.
  elim: l k=> [|l ih] k.
  - by rewrite leqn0=> /eqP ->.
  - rewrite leq_eqVlt=> /orP [/eqP ->|hk]; first exact: leqnn.
    exact: leq_trans (ih k hk) (ltnW (proj2_sig s l)).

have hNext j (s : I) i :
    (proj1_sig s ((step j s).1 i) < proj1_sig s ((step j s).1 i.+1))%N.
  exact: leq_trans (proj2_sig s ((step j s).1 i))
    (hincr_mono s _ _ ((hStep j s).1 i)).
pose next (j : nat) (s : I) : I :=
  exist _ (fun i => proj1_sig s ((step j s).1 i)) (hNext j s).
pose level := fix level j : I :=
  match j with 0%N => exist _ id hInit | k.+1 => next k (level k) end.
have hRefine j i :
    exists t, (i <= t)%N /\ proj1_sig (level j.+1) i = proj1_sig (level j) t.
  exists ((step j (level j)).1 i); split; last by [].
  exact: strict_index_sequence_dominates (hStep j (level j)).1 i.
have hEmbed j k : (k <= j)%N ->
    forall i, exists t, (i <= t)%N /\ proj1_sig (level j) i = proj1_sig (level k) t.
  elim: j k=> [|j ih] k.
  - rewrite leqn0=> /eqP -> i; by exists i.
  - rewrite leq_eqVlt=> /orP [/eqP ->|hk] i; first by exists i.
    have [t [hit he]] := hRefine j i.
    have [v [htv hv]] := ih k hk t.
    exists v; split; first exact: leq_trans hit htv.
    by rewrite he hv.
pose diagonal i := proj1_sig (level i) i.
exists diagonal; split.
  move=> j.
  have [t [ht he]] := hRefine j j.+1.
  rewrite /diagonal he.
  exact: leq_trans (proj2_sig (level j) j) (hincr_mono _ _ _ ht).
pose a j := (step j (level j)).2.
exists a=> j O hO.
have hTail := (hStep j (level j)).2 O hO.
have [N _ hN] := hTail.
exists (maxn N j.+1); first exact: Logic.I.
move=> i hi.
have hNi : (N <= i)%N := leq_trans (leq_maxl N j.+1) hi.
have hji : (j.+1 <= i)%N := leq_trans (leq_maxr N j.+1) hi.
have [t [hit he]] := hEmbed i j.+1 hji i.
change (O (u j (proj1_sig (level i) i))).
rewrite he.
exact: hN t (leq_trans hNi hit).
Qed.
