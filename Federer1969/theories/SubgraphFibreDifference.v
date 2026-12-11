(** Federer (1969), 4.5.9, p. 488. The one-dimensional measure
    of the symmetric difference of two closed sublevels is the
    absolute difference of their heights. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  LebesgueScalarMeasure EuclideanLebesgueBoxes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphFibreDifference.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).

(** Source for [subgraph_right_closed_interval_length]: the half-open
    fibre of the subgraph difference in Federer 4.5.9, p. 488, has the
    ordinary interval length (2.5.17, p. 111). Supporting lemma. *)
Local Lemma subgraph_right_closed_interval_length (a b : R) :
  a <= b -> Leb `]a,b] = (b - a)%:E.
Proof.
move=> hab; apply/eqP; rewrite eq_le; apply/andP; split.
- rewrite -lebesgue_scalar_segment //.
  apply: (@measure_mono R R _ (lebesgue_scalar_is_measure R)).
  move=> t; rewrite /= !in_itv /= => /andP [ht hb].
  by rewrite (ltW ht) hb.
- rewrite -lebesgue_scalar_open_interval //.
  apply: (@measure_mono R R _ (lebesgue_scalar_is_measure R)).
  move=> t; rewrite /= !in_itv /= => /andP [ht hb].
  by rewrite ht (ltW hb).
Qed.

(** Source for [subgraph_fibre_difference_length]: the symmetric
    difference in the Fubini identity of Federer 4.5.9, p. 488,
    has section length |a-b| (supplied proof detail). *)
Lemma subgraph_fibre_difference_length (a b : R) :
  Leb [set t | (t <= a /\ ~ t <= b) \/ (t <= b /\ ~ t <= a)] =
    (`|a - b|)%:E.
Proof.
have [hab|hba] := leP a b.
- have e : [set t | (t <= a /\ ~ t <= b) \/ (t <= b /\ ~ t <= a)] =
      `]a,b].
    apply/seteqP; split=> t /=; rewrite in_itv /=.
      move=> [[hta htb]|[htb hta]]; first by case: htb; exact: le_trans hta hab.
      apply/andP; split=> //; rewrite ltNge; exact/negP.
    move/andP=> [hta htb]; right; split=> //.
    by move=> h; have := lt_le_trans hta h; rewrite ltxx.
  rewrite e (subgraph_right_closed_interval_length hab).
  by rewrite distrC ger0_norm ?subr_ge0.
- have hba' := ltW hba.
  have e : [set t | (t <= a /\ ~ t <= b) \/ (t <= b /\ ~ t <= a)] =
      `]b,a].
    apply/seteqP; split=> t /=; rewrite in_itv /=.
      move=> [[hta htb]|[htb hta]]; last by case: hta; exact: le_trans htb hba'.
      apply/andP; split=> //; rewrite ltNge; exact/negP.
    move/andP=> [htb hta]; left; split=> //.
    by move=> h; have := lt_le_trans htb h; rewrite ltxx.
  by rewrite e (subgraph_right_closed_interval_length hba') ger0_norm ?subr_ge0.
Qed.

End SubgraphFibreDifference.
