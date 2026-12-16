(** Menne (2010), 2.14, pp. 377–378. Apply Hall's theorem to the
    two indexed lists of atoms, counting repeated atoms separately. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP NonnegativeSum WeightedCountingMeasure.
From LovaszPlummer1986 Require Import HallMatching.
From Menne2010 Require Import MultiplePoints MatchingMetric MultiplePointMass
  HallMatchingStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AtomMatching.
Variables (R : realType) (m Q : nat).
Local Notation V := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation I := [the finType of 'I_Q].
Variables (a b : Q.-tuple V) (d : R).
Local Notation A := (menne_qpoint_of_tuple a).
Local Notation B := (menne_qpoint_of_tuple b).
Local Notation outside X :=
  (menne_qpoint_support B `\` \bigcup_(x in X) metric_open_ball x d).
Hypothesis count_assumption :
  forall X : set V, X `<=` menne_qpoint_support A ->
    (menne_multiple_point_mass R A X + menne_multiple_point_mass R B (outside X)
      <= (Q%:R : R)%:E)%E.

Local Lemma atom_mass_index_count (c : Q.-tuple V) (X : set V) :
  menne_multiple_point_mass R (menne_qpoint_of_tuple c) X =
  ((#|[set i : I | `[<X (tnth c i)>]]%SET|)%:R : R)%:E.
Proof.
rewrite menne_multiple_point_massE.
under eq_bigr do rewrite -(fun_if EFin).
rewrite sumEFin; congr EFin.
rewrite -big_mkcond /= sumr_const.
by congr (_ *+ _); apply: eq_card => i; rewrite !inE.
Qed.

(** The permutation clause in the proof of 2.14. *)
Theorem menne_2_14_matching (Q0 : (0 < Q)%N) :
  exists p : 'S_Q, forall i, mdist (tnth a i) (tnth b (p i)) < d.
Proof.
pose edge (i j : I) := mdist (tnth a i) (tnth b j) < d.
have hall (X : {set I}) :
    X \subset [set: I]%SET -> (#|X| <= #|hall_neighbors edge X [set: I]%SET|)%N.
  move=> _.
  pose atoms : set V := [set x | exists i : I, i \in X /\ x = tnth a i].
  have support : atoms `<=` menne_qpoint_support A.
    by move=> x [i [_ ->]]; apply/(menne_qpoint_supportE a); exact: mem_tnth.
  pose left := [set i : I | `[<atoms (tnth a i)>]]%SET.
  pose N := hall_neighbors edge X [set: I]%SET.
  have left_sub : X \subset left.
    by apply/fintype.subsetP=> i Xi; rewrite inE; apply/asboolP; exists i.
  have outsideE : [set j : I | `[<outside atoms (tnth b j)>]]%SET = ~: N.
    apply/setP=> j; rewrite /N /hall_neighbors !inE /=; apply/asboolP/negP.
    - move=> [_ no_ball] /existsP [i /andP [Xi ij]].
      apply: no_ball; exists (tnth a i); first by exists i.
      exact: ij.
    - move=> no_edge; split.
        by apply/(menne_qpoint_supportE b); exact: mem_tnth.
      move=> [x [i [Xi ->]] close]; apply: no_edge.
      by apply/existsP; exists i; rewrite Xi.
  have bound := @count_assumption atoms support.
  rewrite !atom_mass_index_count -/left outsideE -EFinD lee_fin -natrD ler_nat in bound.
  have left_card : (#|X| + #|~: N| <= #|left| + #|~: N|)%N.
    by rewrite leq_add2r; exact: subset_leq_card left_sub.
  have with_complement : (#|X| + #|~: N| <= #|N| + #|~: N|)%N.
    by rewrite cardsC card_ord; exact: leq_trans left_card bound.
  by move: with_complement; rewrite leq_add2r.
have [f [f_on f_inj]] :=
  (lovasz_plummer_1_1_3 edge [set: I]%SET [set: I]%SET).2 hall.
pose zero := Ordinal Q0.
pose g i := odflt zero (f i).
have edge_g i : f i = Some (g i) /\ edge i (g i).
  have [j [_ e fj]] := f_on i (finset.in_setT i).
  by rewrite /g fj.
have ginj : injective g.
  move=> i j e; apply: f_inj; try by rewrite finset.in_setT.
  by rewrite (edge_g i).1 (edge_g j).1 e.
by exists (perm ginj) => i; rewrite permE; exact: (edge_g i).2.
Qed.

End AtomMatching.

(** The distance conclusion of Menne (2010), 2.14. *)
Theorem menne_2_14 (R : realType) : menne_2_14_statement R.
Proof.
move=> m Q d S T _ Q0 d0 bound.
move: bound.
have [a <-] := menne_qpoint_tuple_exists S.
have [b <-] := menne_qpoint_tuple_exists T.
move=> bound.
have [p close] := @menne_2_14_matching R m Q a b d
  (fun X sub => ltac:(rewrite /menne_multiple_point_mass !weighted_counting_measure_sum;
    exact: (@bound X sub))) Q0.
change (menne_matching_distance (menne_qpoint_of_tuple a) (menne_qpoint_of_tuple b)
  < Num.sqrt Q%:R * d).
rewrite menne_matching_distanceE.
apply: le_lt_trans (menne_tuple_distance_le a b p) _.
have q0 : 0 < (Q%:R : R) by rewrite ltr0n.
have d2 : 0 < d ^+ 2 by exact: exprn_gt0.
have d2Q : 0 < (Q%:R : R) * d ^+ 2 := mulr_gt0 q0 d2.
have sqrt_rhs : Num.sqrt (Q%:R : R) * d =
    Num.sqrt ((Q%:R : R) * d ^+ 2).
  by rewrite sqrtrM ?ler0n // sqrtr_sqr ger0_norm ?ltW.
have sum_rhs : (Q%:R : R) * d ^+ 2 = \sum_(i : 'I_Q) d ^+ 2.
  by rewrite sumr_const card_ord -[d ^+ 2 *+ Q]mulr_natr [RHS]mulrC.
rewrite /menne_matching_length sqrt_rhs ltr_sqrt // sum_rhs.
apply: ltr_sum=> [|i _].
  by apply/hasP; exists (Ordinal Q0); rewrite ?mem_index_enum.
have distance0 : mdist (tnth a i) (tnth b (p i)) \in Num.nneg := mdist_ge0 _ _.
have radius0 : d \in Num.nneg := ltW d0.
by rewrite (ltr_sqr distance0 radius0).
Qed.
