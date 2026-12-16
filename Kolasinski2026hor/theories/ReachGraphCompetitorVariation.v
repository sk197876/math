(** MK2, Corollary 3.17. Small endpoint-vanishing variations
    of a path in the open base ball give admissible paths
    in the compact graph. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric RealNormUP HilbertFormCompactness
  InnerConvex NormDifferentialUP NormLinearDomainLaws NormConvexHullDiameter
  SegmentAverage RealMetricBackground.
From MK2 Require Import ReachCompactPaths ReachGraphCharts ReachGraphSegments.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphCompetitorVariation.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation E := (inner_metric_space hX).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation U := R^o.

Theorem mk2_graph_small_variations (A : set V) (f : V -> W) (D : V -> Hom V W)
    (a : V) (r d gamma C : R) (u eta : U -> V) :
  let J := [set x : V | NV (x-a)<r] in
  let K : set E := Iota f @` [set x : V | NV (x-a)<=r] in
  0<=d -> d<r -> 0<=C -> 0<=gamma ->
  (forall z, J z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, J z -> forall v, NW (D z v)<=gamma*NV v) ->
  (forall t, NV (u t-a)<=d) ->
  (forall s t, NV (u s-u t)<=d*`|s-t|) ->
  eta 0=0 -> eta 1=0 ->
  (forall t, NV (eta t)<=C) ->
  (forall s t, NV (eta s-eta t)<=C*`|s-t|) ->
  exists epsilon : R, 0<epsilon /\ epsilon<=1 /\
    forall s, `|s|<epsilon ->
      (forall t, J (u t+s*:eta t)) /\
      let F : U -> E := fun t=>Iota f (u t+s*:eta t) in
      F 0=Iota f (u 0) /\ F 1=Iota f (u 1) /\
      mk2_compact_path_family K (Num.sqrt (1+gamma^+2)*(d+`|s|*C)) F.
Proof.
move=> J K hd hDr hC hg hD hSize hu hLip hu0 hu1 hEta hEtaLip.
pose epsilon := Num.min 1 ((r-d)/(C+1)).
have hp : 0<C+1 by lra.
have hR : 0<r-d by rewrite subr_gt0.
have hE : 0<epsilon by rewrite /epsilon lt_min ltr01 divr_gt0.
have hE1 : epsilon<=1 by rewrite /epsilon ge_min lexx.
exists epsilon; split=> //; split=> // s hs.
have hsC : `|s|*(C+1)<r-d.
  rewrite -ltr_pdivlMr //.
  apply: lt_le_trans hs _.
  by rewrite /epsilon ge_min lexx orbT.
have hS : `|s|*C<r-d.
  apply: le_lt_trans _ hsC.
  by rewrite mulrDr mulr1 lerDl normr_ge0.
pose p t := u t+s*:eta t.
have hP t : J (p t).
  change (NV (u t+s*:eta t-a)<r).
  rewrite addrAC.
  apply: le_lt_trans (inner_norm_triangle hV _ _) _.
  rewrite (real_seminorm_scale GV.1).
  have h := lerD (hu t) (ler_wpM2l (normr_ge0 s) (hEta t)).
  apply: le_lt_trans h _; lra.
split; first exact hP.
split; first by rewrite /p hu0 scaler0 addr0.
split; first by rewrite /p hu1 scaler0 addr0.
split.
- move=> t; exists (p t)=> //; exact: ltW (hP t).
- move=> x y; rewrite inner_metric_distanceE.
  have hConvex : is_inner_convex J := @norm_open_ball_convex R V NV GV a r.
  apply: le_trans (@mk2_graph_chord_upper_bound R m q A J f D gamma hConvex hg hD hSize
    (p x) (p y) (hP x) (hP y)) _.
  have hS0 := sqrtr_ge0 (1+gamma^+2).
  rewrite -[(Num.sqrt (1+gamma^+2)*(d+`|s|*C))*`|x-y|]mulrA.
  apply: (ler_wpM2l hS0).
  have hEq : p x-p y=(u x-u y)+s*:(eta x-eta y).
    by rewrite /p opprD addrACA scalerBr.
  rewrite hEq; apply: le_trans (inner_norm_triangle hV _ _) _.
  rewrite (real_seminorm_scale GV.1) mulrDl -mulrA.
  exact: lerD (hLip x y) (ler_wpM2l (normr_ge0 s) (hEtaLip x y)).
Qed.
End ReachGraphCompetitorVariation.
