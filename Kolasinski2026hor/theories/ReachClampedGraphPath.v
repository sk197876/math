(** MK2, Corollary 3.17. Extend the shortest path by its
    endpoint values. Its base projection is Lipschitz
    and its entire image stays in the open base ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground CurveVariationUP
  LipschitzCurveVariation CurveArcLength SegmentAverage EuclideanBlockLinearMaps.
From MK2 Require Import ReachCompactPaths ReachGraphCharts ReachGraphSegments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachClampedGraphPath.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R (m+q))).
Local Notation NV := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (m+q))).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation p := (@euclidean_first_block_map R m q).

Lemma mk2_clamped_shortest_graph_path (f : V -> W)
    (a b : V) (K : set E) (beta : R^o -> E) d :
  0<=d -> mk2_compact_path_family K d beta ->
  beta 0=Iota f a -> beta 1=Iota f b ->
  (forall t, 0<=t<=1 -> Iota f (p (beta t))=beta t) ->
  (forall L (z:R^o->E), 0<=L -> mk2_compact_path_family K L z ->
    z 0=Iota f a -> z 1=Iota f b -> d <= fine (curve_variation z 0 1)) ->
  let u := fun t:R^o=>p (beta (segment_clamp t)) in
  let c := fun t:R^o=>(Iota f (u t):E) in
  u 0=a /\ u 1=b /\
  (forall s t, NV (u s-u t)<=d*`|s-t|) /\
  (forall t, NV (u t-a)<=d) /\ mk2_compact_path_family K d c /\
  fine (curve_variation c 0 1)=d.
Proof.
move=> hd hBeta ha hb hGraph hMin u c.
have hClamp0 : segment_clamp (0:R)=0 by apply: segment_clamp_id; rewrite lexx ler01.
have hClamp1 : segment_clamp (1:R) = 1 by apply: segment_clamp_id; rewrite lexx ler01.
have hU0 : u 0=a by rewrite /u hClamp0 ha mk2_graph_inclusion_base.
have hU1 : u 1=b by rewrite /u hClamp1 hb mk2_graph_inclusion_base.
have hC t : c t=beta (segment_clamp t) := hGraph _ (segment_clamp_range t).
have hL s t : mdist (c s) (c t) <= d*`|s-t|.
  rewrite !hC.
  exact: le_trans (hBeta.2 _ _) (ler_wpM2l hd (segment_clamp_lipschitz s t)).
have hL0 s t : NV (u s-u t)<=d*`|s-t|.
  have h := hL s t.
  rewrite inner_metric_distanceE in h.
  exact: le_trans (mk2_graph_chord_base_bound f (u s) (u t)) h.
have hBound t : NV (u t-a)<=d.
  have h := hBeta.2 (segment_clamp t) 0.
  have /andP [ht0 ht1] := segment_clamp_range t.
  rewrite ha -hC inner_metric_distanceE subr0 (ger0_norm ht0) in h.
  apply: le_trans (mk2_graph_chord_base_bound f (u t) a) _.
  by apply: le_trans h _; rewrite -{2}(mulr1 d) (ler_wpM2l hd).
have hK : mk2_compact_path_family K d c by split=> // t; rewrite hC; apply: hBeta.1.
have hMin' := hMin d c hd hK (congr1 (Iota f) hU0) (congr1 (Iota f) hU1).
have hFin := @lipschitz_curve_locally_finite_variation R [the metricType R of E] c d hL.
have hMax := @lipschitz_curve_variation_bound R [the metricType R of E] c d 0 1 hL.
have he : fine (curve_variation c 0 1)=d.
  move: hMax; rewrite -(@fineK R _ (@curve_variation_fin_num R [the metricType R of E] c hFin 0 1 ler01))
    lee_fin subr0 mulr1=> hMax.
  by apply/eqP; rewrite eq_le hMax hMin'.
by do 5 (split=> //).
Qed.
End ReachClampedGraphPath.
