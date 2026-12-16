(** Menne (2010), 2.1, pp. 373–374. A positive atomic
    zero-current with total multiplicity Q is represented by its
    multiplicity at each point. Reordering the atoms describes the
    same element of Q_Q. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section MultiplePoints.
Variables (V : eqType) (Q : nat).

Definition menne_atom_count (a : Q.-tuple V) (y : V) : nat :=
  count_mem y a.

Definition menne_qpoint :=
  {m : V -> nat | exists a : Q.-tuple V, m = menne_atom_count a}.

Definition menne_qpoint_of_tuple (a : Q.-tuple V) : menne_qpoint :=
  exist _ (menne_atom_count a) (ex_intro _ a erefl).

Definition menne_multiplicity (A : menne_qpoint) : V -> nat :=
  proj1_sig A.

Definition menne_qpoint_support (A : menne_qpoint) : set V :=
  [set y | (0 < menne_multiplicity A y)%N].

Lemma menne_qpoint_ext (A B : menne_qpoint) :
  menne_multiplicity A =1 menne_multiplicity B -> A = B.
Proof.
case: A B=> a ha [b hb] hab.
have e : a = b := funext hab.
subst b.
by rewrite (Prop_irrelevance ha hb).
Qed.

Lemma menne_qpoint_tuple_exists (A : menne_qpoint) :
  exists a, menne_qpoint_of_tuple a = A.
Proof.
have [a ha] := proj2_sig A.
exists a; apply: menne_qpoint_ext=> y.
by rewrite /menne_multiplicity /= -ha.
Qed.

Definition menne_qpoint_atoms (A : menne_qpoint) : Q.-tuple V :=
  proj1_sig (cid (menne_qpoint_tuple_exists A)).

Lemma menne_qpoint_atomsK (A : menne_qpoint) :
  menne_qpoint_of_tuple (menne_qpoint_atoms A) = A.
Proof. exact: proj2_sig (cid (menne_qpoint_tuple_exists A)). Qed.

Definition menne_repeated_point (y : V) : menne_qpoint :=
  menne_qpoint_of_tuple [tuple y | i < Q].

Lemma menne_qpoint_of_tuple_perm (a b : Q.-tuple V) :
  menne_qpoint_of_tuple a = menne_qpoint_of_tuple b <->
  exists p : 'S_Q, forall i, tnth a i = tnth b (p i).
Proof.
split.
- move=> e.
  have /tuple_permP [p hp] : perm_eq a b.
    apply/allP=> y _; apply/eqP.
    change (menne_multiplicity (menne_qpoint_of_tuple a) y =
      menne_multiplicity (menne_qpoint_of_tuple b) y).
    by rewrite e.
  exists p=> i.
  have et : a = [tuple tnth b (p j) | j < Q] := val_inj hp.
  by rewrite {1}et tnth_mktuple.
- move=> [p hp]; apply: menne_qpoint_ext=> y.
  have e : a = [tuple tnth b (p i) | i < Q].
    by apply: eq_from_tnth=> i; rewrite tnth_mktuple.
  have hperm : perm_eq (val a) (val b).
    by apply/tuple_permP; exists p; rewrite -e.
  change (menne_atom_count a y = menne_atom_count b y).
  by move/seq.permP: hperm => count_equal; apply: count_equal.
Qed.

Lemma menne_qpoint_supportE (a : Q.-tuple V) y :
  menne_qpoint_support (menne_qpoint_of_tuple a) y <-> y \in a.
Proof.
by rewrite /menne_qpoint_support /menne_multiplicity /= /menne_atom_count
  -has_count has_pred1.
Qed.

End MultiplePoints.

Section MultipleGraph.
Variables (X : Type) (V : eqType) (Q : nat).

Definition menne_qvalued_graph (D : set X) (f : X -> menne_qpoint V Q) :
    set (X * V) :=
  [set z | D z.1 /\ menne_qpoint_support (f z.1) z.2].

End MultipleGraph.
