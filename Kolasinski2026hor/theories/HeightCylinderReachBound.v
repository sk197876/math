(** MK2, Remark 4.9. A ball of radius 2r contained in the
    half-reach tube bounds r by one quarter of the reach.
    Follow the normal ray through the centre of the ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP
  RealNormUP HilbertFormCompactness NormalConeUP CoveringFamilyUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From Federer1959 Require Import NormalConeRealisation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCylinderReachBound.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach R n).
Local Notation lreach := (@federer1959_reach_at R n).

Lemma mk2_height_cylinder_radius_finite (M G : set E) (p v a : E) (d r s : R) :
  closed M -> M p -> inner_normal_cone N P M p v -> N v = 1 ->
  0<s -> 0<=d -> d<=s/2 -> 0<r -> a=p+d*:v -> reach M=s%:E ->
  metric_open_ball a (2*r) `<=` G ->
  (forall x, G x -> (D M x<=(s/2)%:E)%E) ->
  r<=s/4.
Proof.
move=> hc hp hV hUnit hs hd hdS hr ha hReach hBall hBound.
apply: contraT; rewrite -ltNge=> hLarge.
pose b := Num.min (d+2*r) s.
have hB : s/2<b.
  rewrite /b lt_min; apply/andP; split; lra.
pose t := (s/2+b)/2.
have htB : t<b by rewrite /t ltr_pdivrMr ?ltr0n //; lra.
have htS : s/2<t by rewrite /t ltr_pdivlMr ?ltr0n //; lra.
have hHalf : 0<s/2 by rewrite divr_gt0 ?ltr0n.
have ht : 0<t := lt_trans hHalf htS.
have ht2 : t<d+2*r.
  by move: htB; rewrite /b lt_min=> /andP [].
have hLoc : (t%:E<lreach M p)%E.
  apply: lt_le_trans (_ : (t%:E<reach M)%E) _.
  - rewrite hReach lte_fin; by move: htB; rewrite /b lt_min=> /andP [].
  - apply: ereal_inf_lbound; by exists p.
have hN := @federer1959_4_8_12_normal_ray R n M p v t hc hp ht hLoc hV hUnit.
pose x := p+t*:v.
have hx : G x.
  apply: hBall.
  change (N (a-x)<2*r).
  have hEq : a-x=(d-t)*:v.
    by rewrite ha /x opprD addrACA addrN add0r -scalerBl.
  rewrite hEq (real_seminorm_scale NX.1) hUnit mulr1.
  have hLess : d-t<=0 by lra.
  rewrite (ler0_norm hLess); lra.
have hDist := (@federer1959_distance_nearest R n M x p hp).2 hN.1.
have hNorm : N (x-p)=t.
  by rewrite /x [p+t*:v]addrC addrK (real_seminorm_scale NX.1) hUnit mulr1 (ger0_norm (ltW ht)).
have hFinal := hBound x hx.
by move: hFinal; rewrite hDist hNorm lee_fin leNgt htS.
Qed.
End HeightCylinderReachBound.
