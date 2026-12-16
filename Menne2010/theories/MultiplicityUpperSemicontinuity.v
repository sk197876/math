(** Menne (2010), proof of Theorem 2.5(1), p. 375.
    The atom count is upper semicontinuous in the point and the
    unordered tuple. A small matching sends every occurrence of the
    new point back to an occurrence of the original point. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals topology lra.
From Federer Require Import MetricProductBackground.
From Menne2010 Require Import MultiplePoints MatchingMetric SheetSeparation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UpperSemicontinuity.
Variables (R : realType) (V : metricType R) (Q : nat).
Local Notation M := [the metricType R of menne_multiple_point_space V Q].
Local Notation P := [the metricType R of metric_product M V].

Lemma menne_atom_count_card (a : Q.-tuple V) (y : V) :
  menne_atom_count a y = #|[set i | tnth a i == y]%SET|.
Proof.
rewrite /menne_atom_count -[tval a]map_tnth_enum count_map cardE size_filter enumT.
by apply: eq_count=> i; rewrite !inE.
Qed.

Lemma menne_multiplicity_local_upper (A : M) (y : V) :
  exists2 r, 0 < r &
    forall (B : M) (z : V),
    menne_matching_distance A B < r -> mdist y z < r ->
    (menne_multiplicity B z <= menne_multiplicity A y)%N.
Proof.
have [r hr gap] := menne_qpoint_separation_radius A y.
exists r=> // B z near_AB near_yz.
have [a ea] := menne_qpoint_tuple_exists A.
have [b eb] := menne_qpoint_tuple_exists B.
rewrite -ea -eb menne_matching_distanceE in near_AB.
pose p := menne_optimal_matching a b.
pose sa := [set i | tnth a i == y]%SET.
pose sb := [set i | tnth b i == z]%SET.
have inclusion : p @^-1: sb \subset sa.
  apply/fintype.subsetP=> i.
  rewrite !inE=> /eqP at_z.
  apply/eqP; apply: contrapT=> /eqP away.
  have at_a : menne_qpoint_support A (tnth a i).
    by rewrite -ea; apply/menne_qpoint_supportE; exact: mem_tnth.
  have distant := @gap (tnth a i) at_a away.
  have length_bound := menne_matching_coordinate_bound a b p i.
  rewrite at_z in length_bound.
  have hz : mdist (tnth a i) z < r := le_lt_trans length_bound near_AB.
  have tri := metric_triangle y z (tnth a i).
  rewrite (metric_sym z (tnth a i)) in tri.
  lra.
rewrite -ea -eb /menne_multiplicity /= !menne_atom_count_card -/sa -/sb.
have equal : #|p @^-1: sb| = #|sb| :=
  @card_preimset [the finType of 'I_Q] p sb (@perm_inj _ p).
rewrite -equal.
exact: subset_leq_card inclusion.
Qed.

Theorem menne_multiplicity_superlevel_closed (k : nat) :
  closed [set a : P | (k <= menne_multiplicity a.1 a.2)%N].
Proof.
suffices hOpen : open (~` [set a : P | (k <= menne_multiplicity a.1 a.2)%N]).
  by have := open_closedC hOpen; rewrite setCK.
rewrite openE=> a ha.
have [r hr hbound] := menne_multiplicity_local_upper a.1 a.2.
apply: (metricType_numDomainType.nbhs_mdistP a _).2.
exists r=> // b near_ab.
change (is_true (mdist a b < r)) in near_ab.
have /andP [hab1 hab2] : (mdist a.1 b.1 < r) && (mdist a.2 b.2 < r).
  by move: near_ab; rewrite metric_product_distanceE gt_max.
have eq_distance : mdist a.1 b.1 = menne_matching_distance a.1 b.1 by [].
rewrite /= eq_distance in hab1.
move=> hb; apply: ha.
exact: leq_trans hb (hbound b.1 b.2 hab1 hab2).
Qed.

End UpperSemicontinuity.
