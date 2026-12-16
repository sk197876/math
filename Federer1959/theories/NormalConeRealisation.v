(** Federer (1959), 4.8(12), pp. 435 and 439–440.
    Identify the normal cone by the realised normal displacements
    and the tangent cone by duality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric RealNormUP HilbertFormCompactness TangentConeUP NormalConeUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointNormal.
From Federer1959 Require Import DualConeProjection RealisedNormalCone RealisedNormalConeConvex
  TangentConeDistanceLimit PolarDirectionalDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalConeRealisation.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation reach := (@federer1959_reach_at R n).
Local Notation D := (@federer1959_distance R n).
Local Notation C := (@federer1959_realised_normal_cone R n).
Local Notation dual := (@federer1959_dual_cone R n).

Lemma federer1959_realised_normal_on_sphere (A : set E) (a v : E) (r : R) :
  A a -> 0<r -> (r%:E<reach A a)%E -> N v=r ->
  (C A a r v <-> federer1959_unique_nearest A (a+v) a).
Proof.
move=> ha hr hR he.
have hv0 : v!=0 by rewrite -(inner_norm_eq0 hP) he gt_eqF.
have h := federer1959_realised_normal_direction ha hr hR hv0.
by rewrite he divff ?scale1r ?gt_eqF in h.
Qed.

Lemma federer1959_realised_normal_in_normal (A : set E) (a : E) (r : R) :
  A a -> 0<r -> (r%:E<reach A a)%E ->
  C A a r `<=` inner_normal_cone N P A a.
Proof.
move=> ha hr hR v hv.
case: (eqVneq v 0) hv=> [->|hv0] hv.
  by move=> u hu; rewrite (bil0l (inner_bilinear hP)).
have hP0 := federer1959_realised_normal_positive_length hv0.
have hW := (federer1959_realised_normal_direction ha hr hR hv0).1 hv.
have hN := @federer1959_nearest_displacement_normal R n A a ((r/N v)*:v) hW.1.
move=> u hu; have hB := hN u hu.
rewrite (bilZl (inner_bilinear hP)) in hB.
change (is_true ((r/N v)*P v u<=0)) in hB.
have hCoef : 0<r/N v by rewrite divr_gt0.
have hScaled : (r/N v)*P v u<=(r/N v)*0 by rewrite mulr0.
by move: hScaled; rewrite ler_pM2l.
Qed.

Theorem federer1959_4_8_12_normal_and_tangent (A : set E) (a : E) (r : R) :
  closed A -> A a -> 0<r -> (r%:E<reach A a)%E ->
  [ /\ inner_normal_cone N P A a=C A a r,
    norm_tangent_cone N A a=dual (inner_normal_cone N P A a) &
    forall u, norm_tangent_cone N A a u -> forall e : R, 0<e ->
      exists c : R, 0<c /\ forall t : R, 0<t -> t<c -> fine (D A (a+t*:u))<t*e].
Proof.
move=> hc ha hr hR.
have hSub := federer1959_realised_normal_in_normal ha hr hR.
have hLimit u : dual (C A a r) u -> forall e : R, 0<e ->
    exists c : R, 0<c /\ forall t, 0<t -> t<c -> fine (D A (a+t*:u))<t*e.
  move=> hu.
  apply: (@federer1959_4_8_11_polar_directional_distance R n A a u r hc ha hr hR).
  move=> v hv hvN.
  exact: hu v ((federer1959_realised_normal_on_sphere ha hr hR hv).2 hvN).
have hTan : norm_tangent_cone N A a=dual (C A a r).
  apply/seteqP; split=> u hu.
  - move=> v hv.
    by rewrite (inner_symmetric hP u v); exact: (hSub v hv) u hu.
  - apply: ((@federer1959_4_8_10_tangent_distance_liminf R n A a u hc ha).2).
    move=> e eta he hEta.
    have [c [hC hB]] := hLimit u hu e he.
    pose t := Num.min c eta/2.
    have hM : 0<Num.min c eta by rewrite lt_min hC hEta.
    have ht : 0<t by rewrite /t divr_gt0 ?ltr0n.
    have hS : t<Num.min c eta.
      rewrite /t ltr_pdivrMr ?ltr0n //; lra.
    move: hS; rewrite lt_min=> /andP [htC htEta].
    by exists t; split=> //; split; [exact: htEta|exact: hB t ht htC].
have hNormal : inner_normal_cone N P A a=C A a r.
  change (dual (norm_tangent_cone N A a)=C A a r).
  rewrite hTan.
  apply: federer1959_dual_cone_bipolar.
  - exact: federer1959_realised_normal_closed.
  - exact: federer1959_realised_normal_zero.
  - exact: federer1959_realised_normal_convex hc ha hr hR.
  - by move=> v t hv ht; exact: federer1959_realised_normal_scale hv ht.
split; first exact: hNormal.
- by rewrite hNormal.
- by rewrite hTan; exact: hLimit.
Qed.


Corollary federer1959_4_8_12_normal_generators (A : set E) (a v : E) (r : R) :
  closed A -> A a -> 0<r -> (r%:E<reach A a)%E ->
  (inner_normal_cone N P A a v <->
    v = 0 \/ exists w c, N w = r /\ federer1959_unique_nearest A (a+w) a /\
      0<=c /\ v = c*:w).
Proof.
move=> hc ha hr hR.
have [hCone _ _] := federer1959_4_8_12_normal_and_tangent hc ha hr hR.
rewrite hCone; split.
- move=> hV; case: (eqVneq v 0)=> [->|hv]; first by left.
  right; exists ((r/N v)*:v), (N v/r).
  have hN := federer1959_realised_normal_positive_length hv.
  have hCoef : 0<r/N v by rewrite divr_gt0.
  have hNear := (federer1959_realised_normal_direction ha hr hR hv).1 hV.
  split.
  + by rewrite (real_seminorm_scale (inner_norm_real_norm hP).1)
      (ger0_norm (ltW hCoef)) divfK ?gt_eqF.
  + split; first exact: hNear.
    split; first by rewrite divr_ge0 ?inner_norm_nonnegative ?ltW.
    have hCancel : (N v/r)*(r/N v) = 1.
      by field; rewrite ?gt_eqF.
    by rewrite scalerA hCancel scale1r.
- move=> [->|[w [c [hNr [hNear [hc0 ->]]]]]].
  + exact: federer1959_realised_normal_zero.
  + apply: federer1959_realised_normal_scale hc0.
    exact: (federer1959_realised_normal_on_sphere ha hr hR hNr).2 hNear.
Qed.

Corollary federer1959_4_8_12_normal_ray (A : set E) (a v : E) (r : R) :
  closed A -> A a -> 0<r -> (r%:E<reach A a)%E ->
  inner_normal_cone N P A a v -> N v = 1 ->
  federer1959_unique_nearest A (a+r*:v) a.
Proof.
move=> hc ha hr hR hv hNv.
have [hCone _ _] := federer1959_4_8_12_normal_and_tangent hc ha hr hR.
have hV : C A a r v by rewrite -hCone.
have hw := federer1959_realised_normal_scale hV (ltW hr).
have hNr : N (r*:v)=r.
  by rewrite (real_seminorm_scale (inner_norm_real_norm hP).1) (ger0_norm (ltW hr)) hNv mulr1.
exact: (federer1959_realised_normal_on_sphere ha hr hR hNr).1 hw.
Qed.
End NormalConeRealisation.
