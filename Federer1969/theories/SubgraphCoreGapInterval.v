(** Federer (1969), 4.5.9 (15), p. 493. The scalar Lebesgue measure
    of the heights between the strict approximate endpoints is their
    extended-real difference, including either infinite endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import LebesgueScalarMeasure MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreGapInterval.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).

(** Source for [subgraph_core_gap_scalar_infinite]: the unbounded
    vertical sections in Federer 4.5.9 (15), p. 493, contain
    finite segments of arbitrarily large length. *)
Local Lemma subgraph_core_gap_scalar_infinite (A : set R) :
  (forall c : R, 0 <= c -> (c%:E <= Leb A)%E) -> Leb A = +oo%E.
Proof.
move=> hLarge; have hp := measure_nonnegative hm A.
case e : (Leb A) => [r| |] //.
- have h := hLarge (`|r| + 1) (addr_ge0 (normr_ge0 _) ler01).
  rewrite e lee_fin in h.
  have hlt : r < `|r| + 1.
    apply: le_lt_trans (ler_norm r) _; by rewrite ltrDl ltr01.
  by have := lt_le_trans hlt h; rewrite ltxx.
by rewrite e in hp.
Qed.

(** Source for [subgraph_core_gap_scalar_interval_length]: the
    scalar length in the last line of the proof of Federer 4.5.9 (15),
    p. 493. The strict inequality excludes the undefined differences. *)
Lemma subgraph_core_gap_scalar_interval_length (a b : \bar R) :
  (a < b)%E ->
  Leb [set s : R | (a <= s%:E)%E /\ (s%:E <= b)%E] = (b - a)%E.
Proof.
case: a b=> [a| |] [b| |] //= hlt.
- have hab : a <= b by move: hlt; rewrite lte_fin=> /ltW.
  have e : [set s : R | (a%:E <= s%:E)%E /\ (s%:E <= b%:E)%E] =
      [set s : R | s \in (`[a,b])].
    apply/seteqP; split=> s; rewrite /= in_itv /= !lee_fin.
    - by move=> [ha hb]; apply/andP; split.
    by move=> /andP[].
  by rewrite e -EFinB lebesgue_scalar_segment.
- apply: subgraph_core_gap_scalar_infinite=> c hc.
  have hLe : a <= a + c by rewrite lerDl.
  have e : a + c - a = c by rewrite [a + c]addrC addrK.
  rewrite -{1}e -(@lebesgue_scalar_segment R a (a + c) hLe).
  apply: (measure_mono hm)=> s; rewrite /= in_itv /=.
  by move=> /andP[ha _]; split; [rewrite lee_fin|exact: leey].
- apply: subgraph_core_gap_scalar_infinite=> c hc.
  have hLe : b - c <= b by rewrite lerBlDr lerDl.
  have e : b - (b - c) = c by rewrite opprB [b + _]addrC subrK.
  rewrite -{1}e -(@lebesgue_scalar_segment R (b - c) b hLe).
  apply: (measure_mono hm)=> s; rewrite /= in_itv /=.
  by move=> /andP[_ hb]; split; [exact: leNye|rewrite lee_fin].
apply: subgraph_core_gap_scalar_infinite=> c hc.
rewrite -{1}[c]subr0 -(@lebesgue_scalar_segment R 0 c hc).
apply: (measure_mono hm)=> s _.
by split; [exact: leNye|exact: leey].
Qed.

End SubgraphCoreGapInterval.
