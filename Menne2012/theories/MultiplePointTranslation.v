(** Menne (2012), 2.1, p. 11. The operation f (+) g translates every
    atom of f(x) by g(x). The weight measure is its push-forward
    under the same translation. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals constructive_ereal.
From Federer Require Import MeasurePushforward.
From Menne2010 Require Import MultiplePoints MultiplePointMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Translation.
Variables (V : zmodType) (Q : nat).
Local Notation Atoms := (Q.-tuple V).
Local Notation Points := (menne_qpoint V Q).

Definition menne_translate_point (v : V) (A : Points) : Points :=
  menne_qpoint_of_tuple [tuple tnth (menne_qpoint_atoms A) i + v | i < Q].

Lemma menne_translate_pointE (v : V) (a : Atoms) :
  menne_translate_point v (menne_qpoint_of_tuple a)
    = menne_qpoint_of_tuple [tuple tnth a i + v | i < Q].
Proof.
have /menne_qpoint_of_tuple_perm [p hp] :=
  menne_qpoint_atomsK (menne_qpoint_of_tuple a).
apply/menne_qpoint_of_tuple_perm; exists p=> i.
by rewrite !tnth_mktuple hp.
Qed.

Definition menne_qvalued_add (X : Type) (f : X -> Points) (g : X -> V) :
    X -> Points :=
  fun x => menne_translate_point (g x) (f x).

Lemma menne_translate_point_support (v : V) (A : Points) :
  menne_qpoint_support (menne_translate_point v A)
    = (fun y => y + v) @` menne_qpoint_support A.
Proof.
have [a <-] := menne_qpoint_tuple_exists A.
rewrite menne_translate_pointE; apply/seteqP; split=> y.
- move/menne_qpoint_supportE/tnthP=> [i ->].
  rewrite tnth_mktuple; exists (tnth a i)=> //.
  by apply/menne_qpoint_supportE; exact: mem_tnth.
- move=> [x /menne_qpoint_supportE/tnthP [i ->] <-].
  apply/menne_qpoint_supportE/tnthP; exists i.
  by rewrite tnth_mktuple.
Qed.

Theorem menne_translate_point_mass (R : realType) (v : V) (A : Points) :
  (@menne_multiple_point_mass R _ Q (menne_translate_point v A))
    = measure_pushforward (fun y : V => y + v)
        (@menne_multiple_point_mass R _ Q A).
Proof.
have [a <-] := menne_qpoint_tuple_exists A.
apply: funext=> E.
rewrite /measure_pushforward menne_translate_pointE !menne_multiple_point_massE.
by apply: eq_bigr=> i _; rewrite tnth_mktuple.
Qed.

End Translation.
