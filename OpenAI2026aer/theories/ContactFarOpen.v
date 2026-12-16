(** OpenAI (2026), Proposition 4.3. The fixed upper cut
    for the distance from the initial configuration. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric Hom MetricSubsetBackground
  TopologicalBorel.
From OpenAI2026aer Require Import NormalList.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FarOpen.
Variables (R : realType) (k Q : nat).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation E := (R_n R k).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Variables (qp : (0 < Q)%N) (a : 'I_Q -> E) (t : R).
Local Notation dist := (@aer_list_distance R k Q qp a).

(** Source for [aer_contact_far_open]: blueprint eq:ct:separated-estimate.
    At a nearby point take a nearest entry of the same list. *)
Lemma aer_contact_far_open : open [set x : X | t < dist x].
Proof.
rewrite openE=> x hx.
apply/(metricType_numDomainType.nbhs_mdistP x _).
exists (dist x-t); first by rewrite /= subr_gt0.
move=> y close.
have [j [dy _]] := @aer_list_nearest R k Q qp a y.
have [_ [_ cmp]] := @aer_list_nearest R k Q qp a x.
have tri := inner_norm_triangle hB (x-y) (y-a j).
rewrite addrA subrK -dy in tri.
have le := le_trans (cmp j) tri.
have small : mdist x y < dist x-t := close.
rewrite inner_metric_distanceE ltrBrDr in small.
by have := lt_le_trans small le; rewrite ltrD2l.
Qed.

(** Source for [aer_contact_far_borel]: blueprint eq:ct:separated-estimate.
    Pull the same set back by the height coordinates. *)
Theorem aer_contact_far_borel (Y : topologicalType) (g : Y -> X) :
    continuous g -> borel_set [set y : Y | t < dist (g y)].
Proof.
move=> cg; apply: open_borel_set.
exact ((continuousP g).1 cg _ aer_contact_far_open).
Qed.
End FarOpen.
