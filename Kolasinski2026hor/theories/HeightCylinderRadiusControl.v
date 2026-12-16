(** MK2, Remark 4.9. The half-reach tube contains the outer
    cylinder interior only at radii bounded by one quarter of
    the reach. Use the normal ray through the centre. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP RealNormUP HilbertFormCompactness
  InnerProductUP NormalConeUP CoveringFamilyUP.
From Allard Require Import AllardGrassmann.
From Federer1959 Require Import ReachDefinition DistanceLipschitz NearestPointDisplacements
  NearestPointContinuity NearestPointNormal PositiveReachClosed.
From MK2 Require Import HeightCurvatureBound.
From Federer1959 Require Import NearestDistanceGradient.
From MK2 Require Import HeightCylinderGeometry HeightOpenThinTube HeightUnitNormal HeightCylinderReachBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCylinderRadiusControl.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation G := (projection_grassmann R n m).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation C := (@mk2_closed_cylinder R n m).

Lemma mk2_height_cylinder_radius_control (M : set E) (q : G) (a : E) (r : R) :
  (m<n)%N -> @mk2_4_1_height_setup R n m M -> 0<r ->
  (forall z, interior (C q a (2*r) (2*r)) z -> (D M z<=(1/2:R)%:E*reach M)%E) ->
  (0<reach M)%E /\ ((4*r)%:E<=reach M)%E.
Proof.
move=> hmn hM hr hB.
pose W := interior (C q a (2*r) (2*r)).
have hBall : metric_open_ball a (2*r) `<=` W := @mk2_open_ball_in_cylinder R n m q a (2*r).
have ha : W a.
  apply: hBall.
  by change (N (a-a)<2*r); rewrite subrr inner_norm0 mulr_gt0 ?ltr0n.
have hW : W !=set0 by exists a.
have hR := mk2_height_positive_reach_of_half_tube hmn hM (open_interior _) hW hB.
split=> //.
have hC := @federer1959_4_2_positive_reach_closed R n M hR.
case hReach: (reach M)=> [s| |].
- have hs : 0<s by move: hR; rewrite hReach lte_fin.
  have haD : (D M a<reach M)%E.
    apply: le_lt_trans (hB a ha) _.
    by rewrite hReach -EFinM lte_fin; lra.
  have hUnp := federer1959_reach_unique haD.
  have hNear := federer1959_nearest_point_specification hUnp.
  pose p := npp M a.
  have hp := inner_nearest_member_law hNear.1.
  have hd := (@federer1959_distance_nearest R n M a p hp).2 hNear.1.
  pose d := fine (D M a).
  have hDN : d=N (a-p) by rewrite /d hd.
  have hd0 : 0<=d by rewrite hDN inner_norm_nonnegative.
  have hHalfS : 1/2*s=s/2 by ring.
  have hds : d<=s/2.
    move: (hB a ha); rewrite hReach hd -EFinM lee_fin -hDN.
    by rewrite hHalfS.
  have [v [hv [hV haV]]] : exists v : E,
      inner_normal_cone N P M p v /\ N v = 1 /\ a=p+d*:v.
    case: (eqVneq d 0)=> [h0|hdN].
    + have hEq : a=p.
        apply/eqP; by rewrite -subr_eq0 -(inner_norm_eq0 hP) -hDN h0 eqxx.
      have [v [hv hV]] := mk2_height_unit_normal_exists hmn hM.1 hp.
      exists v; split=> //; split=> //.
      by rewrite h0 scale0r addr0.
    + have hdP : 0<d by rewrite lt_neqAle eq_sym hdN hd0.
      pose v := federer1959_distance_gradient M a.
      have hV : N v = 1 := federer1959_distance_gradient_norm hUnp hdP.
      have hN := federer1959_nearest_point_normal hNear.1.
      have hv : inner_normal_cone N P M p v.
        move=> z hz; rewrite /v /federer1959_distance_gradient -/d -/p (bilZl (inner_bilinear hP)).
        change (d^-1*P (a-p) z<=0).
        by apply: mulr_ge0_le0; [rewrite invr_ge0|exact: hN z hz].
      exists v; split=> //; split=> //.
      by rewrite /v /federer1959_distance_gradient -/d -/p scalerA mulfV ?scale1r ?gt_eqF // addrC subrK.
  have hBound z (hz : W z) : (D M z<=(s/2)%:E)%E.
    by move: (hB z hz); rewrite hReach -EFinM hHalfS.
  have hSmall := @mk2_height_cylinder_radius_finite R n M W p v a d r s
    hC hp hv hV hs hd0 hds hr haV hReach hBall hBound.
  rewrite lee_fin.
  by move: hSmall; rewrite ler_pdivlMr ?ltr0n // [r*4]mulrC.
- exact: leey.
- by move: hR; rewrite hReach ltNge leNy0.
Qed.
End HeightCylinderRadiusControl.
