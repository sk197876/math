(** MK2, Lemma 4.4. The open tube is defined by the reach and
    reciprocal-curvature distance bounds. Its normal graph
    follows from Federer's nearest-point geometry. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP
  NormDifferentialUP NormClassOneUP NormRegularity NormMetric NormMetricScaleContinuity
  MetricSubsetBackground EuclideanBundleUP EuclideanBlockLinearMaps EuclideanSubmanifoldUP
  TangentConeUP.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition PositiveReachClosed DistanceLipschitz.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From Federer1959 Require Import NearestPointContinuity NearestPointNormalGraph.
From MK2 Require Import HeightCurvatureSecondForm.
From MK2 Require Import ShapeOperatorContraction HeightCurvatureBound NormalBundleAddition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTube.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation hPZ := (@euclidean_inner_productP R (n+n)).
Local Notation NZ := (inner_norm hPZ).
Local Notation GZ := (inner_norm_real_norm hPZ).
Local Notation E := (inner_metric_space hP).
Local Notation EZ := (inner_metric_space hPZ).
Local Notation K := (@mk2_height_curvature_bound R n m).
Local Notation reach := (@federer1959_reach R n).
Local Notation dist := (@federer1959_distance R n).
Local Notation Unp := (@federer1959_unp R n).
Local Notation zeta := (@federer1959_nearest_normal_graph R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation first := (@euclidean_first_block_map R n n).
Local Notation last := (@euclidean_last_block_map R n n).
Local Notation Tan M z := (norm_tangent_cone N M z).

Definition mk2_height_curvature_radius (M : set X) : \bar R :=
  if pselect (K M = 0%E) is left _ then +oo else ((fine (K M))^-1)%:E.

Definition mk2_height_tube (M : set X) : set X :=
  [set x | (dist M x < Order.min (mk2_height_curvature_radius M) (reach M))%E].

Local Lemma height_distance_nonnegative (M : set X) x : (0 <= dist M x)%E.
Proof.
apply: le_ereal_inf_tmp=> _ [a _ <-].
by rewrite lee_fin inner_norm_nonnegative.
Qed.

Lemma mk2_height_tube_nearest (M : set X) x :
  mk2_height_tube M x -> Unp M x.
Proof.
move=> hx; apply: federer1959_reach_unique.
by move: hx; rewrite /mk2_height_tube /= lt_min=> /andP [_ hr].
Qed.

Local Lemma height_tube_closed_nonempty (M : set X) x :
  mk2_height_tube M x -> closed (M : set E) /\ M !=set0.
Proof.
move=> hx.
have hR : (dist M x < reach M)%E by move: hx; rewrite /mk2_height_tube /= lt_min=> /andP [_ hr].
have hRpos := le_lt_trans (height_distance_nonnegative M x) hR.
split; first exact (@federer1959_4_2_positive_reach_closed R n M hRpos).
have [a [ha _]] := mk2_height_tube_nearest hx.
exists a; exact: inner_nearest_member_law ha.
Qed.

Lemma mk2_height_tube_open (M : set X) x :
  mk2_height_tube M x -> norm_domain_interior N (mk2_height_tube M) x.
Proof.
move=> hx; have [hC hM] := height_tube_closed_nonempty hx.
pose bound := Order.min (mk2_height_curvature_radius M) (reach M).
have hFin y := @federer1959_4_8_1_distance_finite R n M hC hM y.
have hDist y : dist M y = (fine (dist M y))%:E := esym (fineK (hFin y)).
have hLT : ((fine (dist M x))%:E < bound)%E by rewrite -hDist.
have [r hr] : exists r : R, (dist M x < r%:E)%E /\ (r%:E <= bound)%E.
  case: bound hLT=> [r| |] hlt.
  - exists r; split; last exact: lexx.
    by rewrite (hDist x).
  - exists (fine (dist M x)+1); split; last exact: leey.
    by rewrite (hDist x) lte_fin ltrDl ltr01.
  - by [].
have hGap : 0 < r-fine (dist M x).
  by move: hr.1; rewrite hDist lte_fin subr_gt0.
exists (r-fine (dist M x)); split=> // w hw.
change (dist M (x+w) < bound)%E.
apply: lt_le_trans _ hr.2.
rewrite hDist lte_fin.
have hL := @federer1959_4_8_1_distance_lipschitz R n M hC hM (x+w) x.
have hW := le_trans (ler_norm (fine (dist M (x+w))-fine (dist M x))) hL.
have hStep : x+w-x = w by rewrite (addrC x w) addrK.
rewrite hStep in hW.
lra.
Qed.

Lemma mk2_height_tube_curvature_product (M : set X) x :
  (K M < +oo)%E -> mk2_height_tube M x ->
  (K M * (N (x-npp M x))%:E < 1)%E.
Proof.
move=> hK hx.
have hx' := mk2_height_tube_nearest hx.
have hPspec := (federer1959_nearest_point_specification hx').1.
have hd := (@federer1959_distance_nearest R n M x (npp M x)
  (inner_nearest_member_law hPspec)).2 hPspec.
have hk0 := @mk2_height_curvature_nonnegative R n m M.
have hFin : K M \is a fin_num by rewrite (ge0_fin_numE hk0).
have hKf : K M = (fine (K M))%:E := esym (fineK hFin).
have hLT : (dist M x < mk2_height_curvature_radius M)%E by
  move: hx; rewrite /mk2_height_tube /= lt_min=> /andP [hr _].
rewrite /mk2_height_curvature_radius in hLT.
case: pselect hLT=> [hZero|hNZ] hLT; first by rewrite hZero mul0e lte_fin ltr01.
have hPos : 0 < fine (K M).
  have hKpos : (0 < K M)%E by rewrite lt_neqAle hk0 andbT eq_sym; apply/eqP.
  by move: hKpos; rewrite hKf lte_fin.
rewrite hKf -EFinM lte_fin.
rewrite hd lte_fin -div1r (ltr_pdivlMr _ _ hPos) in hLT.
by rewrite mulrC.
Qed.

Lemma mk2_height_tube_normal_graph_class_zero (M : set X) :
  norm_class_zero N NZ (mk2_height_tube M) (zeta M).
Proof.
move=> x hx; split; first exact: mk2_height_tube_open hx.
move=> eps he.
have [hC hM] := height_tube_closed_nonempty hx.
pose sx : @metric_subset R E (Unp M) := exist _ x (mem_set (mk2_height_tube_nearest hx)).
have hc := @federer1959_nearest_normal_graph_continuous R n M hC hM.
have hnb : nbhs (zeta M x : EZ) [set y | mdist (zeta M x : EZ) y < eps].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP (zeta M x : EZ) _)).
  by exists eps.
have hb := hc sx _ hnb.
have [d hd hClose] := proj1 (metricType_numDomainType.nbhs_mdistP sx _) hb.
exists d; split=> // w hw hwN.
pose sw : @metric_subset R E (Unp M) := exist _ (x+w) (mem_set (mk2_height_tube_nearest hw)).
have hE : mdist sx sw < d.
  change (is_true (N (x-(x+w)) < d)).
  by rewrite opprD addrA subrr add0r inner_normN.
have heps := hClose sw hE.
change (is_true (NZ (zeta M x-zeta M (x+w)) < eps)) in heps.
by rewrite (real_seminorm_subtract GZ.1).
Qed.
End HeightTube.
