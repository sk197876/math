(** MK2, Remark 4.2. The nearest normal graph has class one
    near each base point, using a local domain of uniqueness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity NormOpenDomainLaws NormClassHigherDerivative
  MetricSubsetBackground EuclideanBundleUP EuclideanBlockLinearMaps EuclideanSubmanifoldUP TangentConeUP.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From Federer1959 Require Import NearestPointContinuity NearestPointNormalGraph.
From MK2 Require Import HeightCurvatureSecondForm HeightNormalGraphClass HeightLocalNearest.
From MK2 Require Import ShapeOperatorContraction HeightCurvatureBound NormalBundleAddition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightLocalNearestClass.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation GN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation E := (inner_metric_space hP).
Local Notation EZ := (inner_metric_space (@euclidean_inner_productP R (n+n))).
Local Notation zeta := (@federer1959_nearest_normal_graph R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation Unp := (@federer1959_unp R n).
Local Notation P := (@euclidean_first_block_map R n n).
Local Notation Q := (@euclidean_last_block_map R n n).
Local Notation K := (@mk2_height_curvature_bound R n m).
Local Notation Tan M z := (norm_tangent_cone (N n) M z).

Lemma mk2_height_local_nearest_graph_class (M : set E) (a : E) :
  @mk2_4_1_height_setup R n m M -> M a ->
  exists (A : set E), A a /\ (forall x, A x -> Unp M x) /\
    norm_class (GN n) (GN (n+n)) A (zeta M) 1%N.
Proof.
move=> [hM hK] ha.
have [r [hr hNear]] := @mk2_height_local_nearest_point R n m M a hM ha.
have hK0 := @mk2_height_curvature_nonnegative R n m M.
have hKFin : K M \is a fin_num by rewrite (ge0_fin_numE hK0).
pose c := fine (K M).
have hKE : K M = c%:E := esym (fineK hKFin).
have hc : 0<=c by move: hK0; rewrite hKE lee_fin.
pose rho := Num.min r (1/(c+1)).
have hRho : 0<rho by rewrite /rho lt_min hr divr_gt0 ?ltr01 //; lra.
pose A := [set x : E | N n (x-a)<rho].
have haA : A a by rewrite /A /= subrr inner_norm0.
have hNearA x (hx : A x) : Unp M x /\ Unp (closure M) x /\ npp M x = npp (closure M) x.
  apply: hNear; apply: lt_le_trans hx _.
  by rewrite /rho ge_min lexx.
have hMnp x (hx : A x) := (hNearA x hx).1.
have hCnp x (hx : A x) := (hNearA x hx).2.1.
have hG x (hx : A x) : zeta (closure M) x = zeta M x.
  by rewrite /federer1959_nearest_normal_graph -(hNearA x hx).2.2.
have hAin x (hx : A x) : norm_domain_interior (N n) A x.
  exact: (@norm_open_ball_domain_interior R X (N n) (GN n) a rho x hx).
exists A; split=> //; split; first exact hMnp.
apply: (@mk2_height_normal_graph_class_one R n m M A (zeta M) hM).
- apply: (@norm_class_zero_domain_agreement R X Z (N n) (N (n+n)) A (zeta (closure M)) (zeta M) hG).
  have hClosed : closed (closure M) := @closed_closure [the topologicalType of E] M.
  have hNon : closure M !=set0 by exists a; exact: subset_closure ha.
  have hCont := @federer1959_nearest_normal_graph_continuous R n (closure M) hClosed hNon.
  move=> x hx; split; first exact: hAin.
  move=> eps he.
  pose p : @metric_subset R E (Unp (closure M)) := exist _ x (mem_set (hCnp x hx)).
  pose center : EZ := zeta (closure M) x.
  have hBall : nbhs center [set z | mdist center z<eps].
    apply: (proj2 (metricType_numDomainType.nbhs_mdistP center _)).
    by exists eps.
  have hB := hCont p _ hBall.
  have [d hd hStep] := proj1 (metricType_numDomainType.nbhs_mdistP p _) hB.
  exists d; split=> // w hw hwN.
  pose q : @metric_subset R E (Unp (closure M)) := exist _ (x+w) (mem_set (hCnp _ hw)).
  have hdq : mdist p q < d.
    change (is_true (N n (x-(x+w)) < d)).
    by rewrite opprD addrA subrr add0r inner_normN.
  have h := hStep q hdq.
  change (is_true (N (n+n) (zeta (closure M) x-zeta (closure M) (x+w)) < eps)) in h.
  by rewrite (real_seminorm_subtract (GN (n+n)).1).
- by move=> x hx; exact: federer1959_nearest_normal_graph_member (hMnp x hx).
- move=> x hx; rewrite /mk2_normal_bundle_addition hom_addE.
  exact: federer1959_nearest_normal_graph_adds.
- move=> x hx B hB.
  have hNx := (federer1959_nearest_normal_graph_member (hMnp x hx)).1.
  have hLe : (mk2_second_fundamental_form_norm (Tan M (P (zeta M x))) B <= K M)%E.
    rewrite (mk2_4_2_curvature_second_form hM).
    apply: ereal_sup_ubound; right; by exists (P (zeta M x)), B.
  have [_ hQ] := federer1959_nearest_normal_graph_blocks M x.
  apply: le_lt_trans (lee_wpmul2r _ hLe) _.
  + by rewrite lee_fin inner_norm_nonnegative.
  + rewrite hQ hKE -EFinM lte_fin.
    have hD := inner_nearest_minimal_law (federer1959_nearest_point_specification (hMnp x hx)).1 ha.
    have hND := inner_norm_nonnegative hP (x-a).
    have hSmall : N n (x-a) < 1/(c+1).
      apply: lt_le_trans hx _.
      by rewrite /rho ge_min lexx orbT.
    have hCpos : 0 < c+1 by lra.
    rewrite (ltr_pdivlMr _ _ hCpos) in hSmall.
    nra.
Qed.
End HeightLocalNearestClass.
