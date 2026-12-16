(** MK2, Corollary 3.17. Compare with the graph of the base
    segment, attain the shortest path on the compact graph,
    then bound its base excursion by its length. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP RelativeClassUP InnerConvex NormConvexHullDiameter CurveVariationUP
  EuclideanBlockLinearMaps.
From MK2 Require Import PositiveCosineZero.
From MK2 Require Import ReachGraphCharts ReachBallGeometry ReachGraphSegments
  ReachGraphDomain ReachCompactGraph ReachCompactPaths ReachMinimumLength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachShortestGraph.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation E := (inner_metric_space hX).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation p := (@euclidean_first_block_map R m q).
Local Notation pi := (@mk2_pi R).
Local Notation closedB a r := ([set x : V | NV (x-a)<=r]).
Local Notation openB a r := ([set x : V | NV (x-a)<r]).

Theorem mk2_shortest_graph_path (f : V -> W) (D : V -> Hom V W)
    (a b c : V) (r : \bar R) (rho gamma : R) :
  let A := mk2_graph_closed_base c r in
  let O := mk2_graph_open_base c r in
  let K : set E := Iota f @` (closedB a (pi*rho)) in
  @norm_class_relative R V W NV NW GV GW A A f 2 ->
  (((NV (a-c)+pi*rho)%R)%:E <= r)%E ->
  0 < rho -> 0 <= gamma -> gamma < 1 ->
  b != a -> NV (b-a) < 2*rho ->
  (forall z, O z -> has_norm_differential NV NW O f z (D z)) ->
  (forall z, O z -> forall v, NW (D z v) <= gamma*NV v) ->
  exists (d : R) (beta : R^o -> E),
    0 < d /\ d < pi*rho /\ beta 0=Iota f a /\ beta 1=Iota f b /\
    mk2_compact_path_family K d beta /\ fine (curve_variation beta 0 1)=d /\
    (forall t : R, 0 <= t <= 1 ->
      openB a (pi*rho) (p (beta t)) /\ O (p (beta t)) /\ Iota f (p (beta t))=beta t) /\
    forall L (z : R^o -> E), 0 <= L -> mk2_compact_path_family K L z ->
      z 0=Iota f a -> z 1=Iota f b -> d <= fine (curve_variation z 0 1).
Proof.
move=> A O K hRel hMargin hR hG0 hG1 hBa hB hD hDsize.
have hRoot1 : (1:R) <= Num.sqrt 2.
  rewrite -(@ler_pXn2r _ 2) ?nnegrE ?sqrtr_ge0 ?ler01 //.
  by rewrite sqr_sqrtr ?ler0n // expr1n ler1n.
have hPi2 : (2:R) < pi.
  apply: le_lt_trans _ (@mk2_two_sqrt_two_lt_pi R).
  by rewrite -{1}(mulr1 (2:R)) (ler_pM2l (ltr0n R 2)).
have hRadii : 2*rho < pi*rho by rewrite (ltr_pM2r hR).
pose J := closedB a (2*rho).
have hJ z (hz : J z) : O z.
  exact: (@mk2_graph_nearest_margin R m c a r rho z hMargin).2 (le_lt_trans hz hRadii).
have hJK : J `<=` closedB a (pi*rho).
  by move=> z hz; exact: le_trans hz (ltW hRadii).
have hConvex : is_inner_convex J := @norm_ball_inner_convex R V NV GV a (2*rho).
have hA : J a by rewrite /J /= subrr inner_norm0 mulr_ge0 ?ler0n ?(ltW hR).
have hB' : J b := ltW hB.
have [z [hz0 [hz1 [hzJ hzLip]]]] :=
  @mk2_graph_segment_competitor R m q O J f D gamma a b
    hConvex hG0 hA hB' (fun x hx=>hD x (hJ x hx)) (fun x hx=>hDsize x (hJ x hx)).
pose C := Num.sqrt (1+gamma^+2)*NV (b-a).
have hC0 : 0 <= C by rewrite /C mulr_ge0 ?sqrtr_ge0 ?inner_norm_nonnegative.
have hGroot : Num.sqrt (1+gamma^+2) < Num.sqrt 2.
  have hS0 : 0 <= 1+gamma^+2 by rewrite addr_ge0 ?ler01 ?exprn_ge0.
  have hS : gamma^+2 < (1:R)^+2 by rewrite ltr_pXn2r ?nnegrE ?hG0 ?ler01.
  rewrite -(@ltr_pXn2r _ 2) ?nnegrE ?sqrtr_ge0 // !sqr_sqrtr ?ler0n //.
  have hTwo : (2:R) = 1+(1:R)^+2 by rewrite expr1n.
  by rewrite hTwo ltrD2l.
have hC : C < pi*rho.
  have hC1 : C <= Num.sqrt 2 * NV (b-a).
    rewrite /C; exact (ler_wpM2r (inner_norm_nonnegative hV (b-a)) (ltW hGroot)).
  have hRootPos : 0 < Num.sqrt (2:R) by rewrite sqrtr_gt0 ltr0n.
  have hC2 : Num.sqrt 2 * NV (b-a) < Num.sqrt 2 * (2*rho).
    by rewrite (ltr_pM2l hRootPos).
  have hC3 : Num.sqrt 2 * (2*rho) < pi*rho.
    by rewrite mulrA [(Num.sqrt 2)*2]mulrC (ltr_pM2r hR) mk2_two_sqrt_two_lt_pi.
  exact: le_lt_trans hC1 (lt_trans hC2 hC3).
have hK0 : compact K.
  apply: (@mk2_compact_graph_piece R m q A (closedB a (pi*rho)) f 2 hRel _).
  - by move=> x hx; exact: (@mk2_graph_nearest_margin R m c a r rho x hMargin).1 hx.
  - exact: mk2_compact_base_ball.
have hzK t : K (z t).
  have [x [hx <-]] := hzJ t.
  by exists x; first exact: hJK hx.
have hCompetitor : exists w : R^o -> E, mk2_compact_path_family K C w /\
    w 0=Iota f a /\ w 1=Iota f b.
  by exists z.
have [d [beta [hd [hdC [hBeta [h0 [h1 [hLen hMin]]]]]]]] :=
  @mk2_shortest_path_length R [the metricType R of E] K (Iota f a) (Iota f b) C
    hK0 hC0 hCompetitor.
have hdR := le_lt_trans hdC hC.
have hd1 : NX (Iota f b-Iota f a) <= d.
  have h := hBeta.2 1 0.
  by rewrite h1 h0 inner_metric_distanceE subr0 normr1 mulr1 in h.
have hdPos : 0 < d.
  have hPos : 0 < NV (b-a) by rewrite inner_norm_gt0 subr_eq0.
  exact: lt_le_trans hPos (le_trans (mk2_graph_chord_base_bound f b a) hd1).
exists d,beta; do 6 (split=> //).
split; last exact hMin.
move=> t /andP [ht0 ht1].
have [x [hx hxe]] := hBeta.1 t.
have hPx : p (beta t)=x by rewrite -hxe mk2_graph_inclusion_base.
have hBeta0 := hBeta.2 t 0.
rewrite h0 -hxe inner_metric_distanceE subr0 (ger0_norm ht0) in hBeta0.
have hDt : d*t <= d by rewrite -{2}(mulr1 d) (ler_wpM2l hd).
have hL := le_trans (mk2_graph_chord_base_bound f x a) (le_trans hBeta0 hDt).
have hOpen : NV (x-a) < pi*rho := le_lt_trans hL hdR.
rewrite hPx; split; first exact hOpen.
split; last exact hxe.
exact: (@mk2_graph_nearest_margin R m c a r rho x hMargin).2 hOpen.
Qed.
End ReachShortestGraph.
