(** MK2, Corollary 3.17. A base segment gives a graph path
    with the printed factor sqrt(1 + gamma squared). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP
  EuclideanMetricProduct EuclideanBlockLinear EuclideanBlockCoordinates EuclideanBlockLinearMaps
  InnerConvex NormDifferentialUP NormDifferentialConvexBound SegmentAverage.
From MK2 Require Import ReachGraphCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphSegments.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation VX := (inner_metric_space hV).
Local Notation WX := (inner_metric_space hW).
Local Notation EX := (inner_metric_space hX).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation p := (@euclidean_first_block_map R m q).

Lemma mk2_graph_chord_square (f : V -> W) (x y : V) :
  NX (Iota f x-Iota f y)^+2 = NV (x-y)^+2+NW (f x-f y)^+2.
Proof.
rewrite /mk2_graph_inclusion -(@euclidean_block_join_difference R m q ((x:VX),(f x:WX)) (y,f y)).
by rewrite !inner_norm_sqr euclidean_block_join_inner.
Qed.

Lemma mk2_graph_chord_base_bound (f : V -> W) (x y : V) :
  NV (x-y) <= NX (Iota f x-Iota f y).
Proof.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
by rewrite mk2_graph_chord_square lerDl exprn_ge0 ?inner_norm_nonnegative.
Qed.

Lemma mk2_graph_chord_upper_bound (A K : set V) (f : V -> W) (D : V -> Hom V W) (g : R) :
  is_inner_convex K -> 0 <= g ->
  (forall z, K z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, K z -> forall v, NW (D z v) <= g*NV v) ->
  forall x y, K x -> K y -> NX (Iota f x-Iota f y) <= Num.sqrt (1+g^+2)*NV (x-y).
Proof.
move=> hK hg hD hBound x y hx hy.
have hLip := @norm_differential_convex_bound R V W NV NW GV GW A K f g hK hg
  (fun z hz => ex_intro _ (D z) (conj (hD z hz) (hBound z hz))) x y hx hy.
have hs0 : 0 <= 1+g^+2 by rewrite addr_ge0 ?ler01 ?exprn_ge0.
have hR0 : 0 <= Num.sqrt (1+g^+2)*NV (x-y) by rewrite mulr_ge0 ?sqrtr_ge0 ?inner_norm_nonnegative.
have hProduct : 0 <= g*NV (x-y) := mulr_ge0 hg (inner_norm_nonnegative hV _).
have hSquare : NW (f x-f y)^+2 <= (g*NV (x-y))^+2.
  by rewrite ler_pXn2r ?nnegrE ?inner_norm_nonnegative ?hProduct.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative ?hR0 //.
rewrite mk2_graph_chord_square exprMn sqr_sqrtr // mulrDl mul1r.
by rewrite lerD2l -exprMn.
Qed.

Lemma mk2_graph_segment_competitor (A K : set V) (f : V -> W) (D : V -> Hom V W)
    (g : R) (a b : V) :
  is_inner_convex K -> 0 <= g -> K a -> K b ->
  (forall z, K z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, K z -> forall v, NW (D z v) <= g*NV v) ->
  exists F : R^o -> EX,
    F 0=Iota f a /\ F 1=Iota f b /\ (forall t, (Iota f @` K) (F t)) /\
    forall s t, mdist (F s) (F t) <= (Num.sqrt (1+g^+2)*NV (b-a)) * `|s-t|.
Proof.
move=> hK hg ha hb hD hBound.
pose c (t : R^o) := segment_clamp t.
pose p (t : R^o) := a+c t*:(b-a).
pose F (t : R^o) : EX := Iota f (p t).
have hP t : K (p t).
  have /andP [h0 h1] := segment_clamp_range t.
  have h := hK a b ha hb (c t) h0 h1.
  have he : p t = (1-c t)*:a+c t*:b.
    by rewrite /p scalerBl scalerBr scale1r addrA addrAC.
  by rewrite he.
have hC0 : c 0=0 by apply: segment_clamp_id; rewrite lexx ler01.
have hC1 : c 1= 1 by apply: segment_clamp_id; rewrite lexx ler01.
exists F; split; first by rewrite /F /p hC0 scale0r addr0.
split; first by rewrite /F /p hC1 scale1r addrC subrK.
split; first by move=> t; exists (p t); first exact: hP.
move=> s t.
change (NX (Iota f (p s)-Iota f (p t)) <= (Num.sqrt (1+g^+2)*NV (b-a)) * `|s-t|).
apply: le_trans (@mk2_graph_chord_upper_bound A K f D g hK hg hD hBound (p s) (p t) (hP s) (hP t)) _.
have hDiff : p s-p t=(c s-c t)*:(b-a).
  by rewrite /p [a+c s*:(b-a)]addrC addrKA scalerBl.
rewrite hDiff (real_seminorm_scale GV.1) [(`|c s-c t|)*_]mulrC mulrA.
apply: ler_wpM2l; last exact: segment_clamp_lipschitz.
by rewrite mulr_ge0 ?sqrtr_ge0 ?inner_norm_nonnegative.
Qed.
End ReachGraphSegments.
