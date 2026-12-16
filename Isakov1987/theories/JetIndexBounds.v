(** Isakov (1987), §1 and Lemma 1. The multiindices of total
    degree at most r can be enumerated together, or grouped into
    their homogeneous degrees for Federer's Taylor expansion. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets.
From Federer Require Import SymmetricMultiIndices SymmetricIndexBounds SymmetricCoordinateDualBasis.
From Isakov1987 Require Import ApproximateJet PolynomialSampling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section JetIndexBounds.
Variables n r : nat.
Local Notation M := (symmetric_multi_index n).
Local Notation degree := (@symmetric_multi_degree n).
Local Notation A := {ffun 'I_n -> 'I_r.+1}.
Local Notation P := (@isakov_lemma_1_degree_indices n r).
Local Notation forget := (@isakov_1_multi_index n r).
Local Notation degrees := ('I_r.+1).
Local Notation H i := (symmetric_indices n i).
Local Notation all_degrees := {i : degrees & H i}.

Definition isakov_1_bound_index (a : M) (small : (degree a <= r)%N) : A :=
  [ffun j => Ordinal (n:=r.+1) (ltac:(by rewrite ltnS; exact: leq_trans (symmetric_multi_entry_bound a j) small))].
Local Notation bound := (@isakov_1_bound_index).

Lemma isakov_1_bound_indexK (a : M) small : forget (bound a small) = a.
Proof. by apply/ffunP=> j; rewrite /forget /bound !ffunE. Qed.

Lemma isakov_1_degree_indicesE (b : A) : P b = (degree (forget b) <= r)%N.
Proof.
rewrite /P /degree /forget; congr (_ <= _)%N.
by apply: eq_bigr=> j _; rewrite ffunE.
Qed.

Lemma isakov_1_forget_index_injective : injective forget.
Proof.
move=> a b equal; apply/ffunP=> j; apply: val_inj.
by move: (congr1 (fun t : M => t j) equal); rewrite /forget !ffunE.
Qed.

Definition isakov_1_join_degrees (t : all_degrees) : A :=
  bound (symmetric_indices_unbound (tagged t))
    (ltac:(by rewrite symmetric_indices_unbound_degree; exact: leq_ord (tag t))).
Local Notation join := isakov_1_join_degrees.

Lemma isakov_1_join_degreesE (t : all_degrees) :
  forget (join t) = symmetric_indices_unbound (tagged t).
Proof. exact: isakov_1_bound_indexK. Qed.

Lemma isakov_1_join_degrees_small (t : all_degrees) : P (join t).
Proof. by rewrite isakov_1_degree_indicesE isakov_1_join_degreesE symmetric_indices_unbound_degree; exact: leq_ord. Qed.

Lemma isakov_1_join_degrees_bijective : {on [pred a | P a], bijective join}.
Proof.
have choose_degree (a : A) : exists t : all_degrees, P a -> join t = a.
  case Ha : (P a); last first.
    pose zero : symmetric_degree_indices n 0 := Sub (symmetric_multi_zero n)
      (introT eqP (@symmetric_multi_degree_zero n)).
    by exists (@Tagged degrees ord0 (fun i => H i) (symmetric_indices_bound zero)).
  have fits : (degree (forget a) <= r)%N by move: Ha; rewrite isakov_1_degree_indicesE.
  pose i : degrees := @Ordinal r.+1 (degree (forget a)) (ltac:(by rewrite ltnS)).
  pose b : symmetric_degree_indices n i := Sub (forget a) (eqxx (degree (forget a))).
  exists (@Tagged degrees i (fun j => H j) (symmetric_indices_bound b))=> _.
  apply: isakov_1_forget_index_injective.
  rewrite isakov_1_join_degreesE /=.
  exact: (congr1 val (symmetric_indices_boundK b)).
have [split_degree splitK] := choice choose_degree.
have join_inj : injective join.
  case=> i a [j b] equal.
  have unbound : symmetric_indices_unbound a = symmetric_indices_unbound b.
    by move: (congr1 forget equal); rewrite !isakov_1_join_degreesE.
  have ij : i = j.
    apply: val_inj.
    by move: (congr1 degree unbound); rewrite !symmetric_indices_unbound_degree.
  subst j; congr (@Tagged degrees i (fun j => H j) _).
  exact: (@symmetric_indices_unbound_injective n i _ _ unbound).
exists split_degree.
- move=> t _; apply: join_inj; exact: splitK _ (isakov_1_join_degrees_small t).
- by move=> a /[!inE]; exact: splitK.
Qed.

Lemma isakov_1_sum_by_degree (V : zmodType) (F : M -> V) :
  \sum_(a : A | P a) F (forget a) = \sum_(i : degrees) \sum_(b : H i) F (symmetric_indices_unbound b).
Proof.
rewrite (reindex join isakov_1_join_degrees_bijective) /=.
under eq_bigr do rewrite isakov_1_join_degreesE.
rewrite sig_big_dep /=; apply: eq_bigl=> t.
by rewrite isakov_1_join_degrees_small.
Qed.

End JetIndexBounds.
