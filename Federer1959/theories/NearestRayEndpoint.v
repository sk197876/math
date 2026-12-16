(** Federer (1959), 4.8(6), pp. 434 and 437. A finite positive
    endpoint of a ray of unique nearest-point displacements
    cannot be interior to the uniqueness domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP
  NormDifferentialUP NormMetric HilbertFormCompactness MetricClosedBalls RealNormUP
  NormBoundedLinearTopology InnerNormTopologyAdapters.
From Federer1959 Require Import ReachDefinition DistanceLipschitz NearestPointDisplacements
  NearestPointContinuity.
From Federer1959 Require Import NearestDistanceGradient NearestRayStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestRayEndpoint.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation S := (real_norm_metric_space NX).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation unp := (@federer1959_unp R n).
Local Notation D := (@federer1959_distance R n).
Local Notation grad := (@federer1959_distance_gradient R n).

Definition federer1959_ray_endpoint (A : set E) (a v : E) : \bar R :=
  ereal_sup [set t%:E | t in [set t : R | federer1959_unique_nearest A (a+t*:v) a]].

Lemma federer1959_ray_endpoint_nearest (A : set E) (a v : E) (r : R) :
  A a -> 0<=r -> federer1959_ray_endpoint A a v=r%:E ->
  is_inner_nearest hP (a+r*:v) A a.
Proof.
move=> ha hR hEnd.
apply/(federer1959_nearest_displacementsP (r*:v) ha)=> b hb.
rewrite federer1959_displacement_weak_halfspace (bilZl (inner_bilinear hP)).
case: (leP (P v (b-a)) 0)=> hSign.
- apply: le_trans _ (sqr_ge0 _).
  exact: mulr_ge0_le0 (ler0n R 2) (mulr_ge0_le0 hR hSign).
- apply: contraT; rewrite -ltNge=> hLt.
  pose s := N (b-a)^+2/(2*P v (b-a)).
  have h2 : 0<2*P v (b-a) by rewrite mulr_gt0 ?ltr0n.
  have hs : s<r.
    rewrite /s ltr_pdivrMr //.
    by rewrite mulrCA.
  have hBound : (s%:E < federer1959_ray_endpoint A a v)%E by rewrite hEnd lte_fin.
  have [_ [t hT <-] hst] := ereal_sup_gt hBound.
  rewrite lte_fin in hst.
  have hComp := (federer1959_nearest_displacementsP (t*:v) ha).1 hT.1 b hb.
  rewrite federer1959_displacement_weak_halfspace (bilZl (inner_bilinear hP)) in hComp.
  have hStrict : N (b-a)^+2<t*(2*P v (b-a)).
    by move: hst; rewrite /s ltr_pdivrMr.
  by move: (lt_le_trans hStrict (ltac:(by rewrite mulrCA; exact hComp))); rewrite ltxx.
Qed.

Theorem federer1959_4_8_6_ray_endpoint (A : set E) (a v : E) (r : R) :
  closed A -> A a -> 0<r -> federer1959_ray_endpoint A a v=r%:E ->
  ~ norm_domain_interior N (unp A) (a+r*:v).
Proof.
move=> hC ha hr hEnd hI.
have hv0 : v!=0.
  apply/eqP=> hv; move: hEnd; rewrite hv=> hEnd.
  have hSelf : federer1959_unique_nearest A a a.
    split.
    + constructor=> // z hz; by rewrite subrr inner_norm0 inner_norm_nonnegative.
    + move=> b hB.
      have hN0 := inner_nearest_minimal_law hB ha.
      rewrite subrr inner_norm0 in hN0.
      have hz : N (a-b)=0 by have hN1 := inner_norm_nonnegative hP (a-b); lra.
      apply/eqP; by rewrite eq_sym -subr_eq0 -(inner_norm_eq0 hP) hz eqxx.
  have hSup : ((r+1)%:E<=federer1959_ray_endpoint A a (0%R:E))%E.
    apply: ereal_sup_ubound; exists (r+1)=> //=.
    by rewrite scaler0 addr0.
  move: hSup; rewrite hEnd lee_fin=> hBad; lra.
have hv : 0<N v by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
have hrN : 0<r*N v := mulr_gt0 hr hv.
pose x := a+r*:v.
have hA : A !=set0 by exists a.
have hX : unp A x := norm_domain_interior_member NX hI.
have hN := federer1959_ray_endpoint_nearest ha (ltW hr) hEnd.
have [a' [hNear hUni]] := hX.
have hQ : federer1959_unique_nearest A x a.
  by split=> // b hb; rewrite (hUni b hb) (hUni a hN).
have hx : x-a=r*:v by rewrite /x [a+r*:v]addrC addrK.
have hRad : N (x-a)=r*N v by rewrite hx (real_seminorm_scale NX.1) (ger0_norm (ltW hr)).
have hD : D A x = (r*N v)%:E by rewrite -hRad; exact: (federer1959_distance_nearest x ha).2 hN.
have hGua : npp A x=a := hQ.2 _ (federer1959_nearest_point_specification hX).1.
have hG : grad A x=(N v)^-1*:v.
  have he : (r*N v)^-1*r=(N v)^-1 by field; rewrite ?gt_eqF.
  by rewrite /federer1959_distance_gradient hGua hx hD scalerA he.
have hIn z : norm_domain_interior N (unp A) z <-> interior (unp A : set S) z :=
  norm_domain_interior_neighbourhood NX _ _.
have hi : interior (unp A : set S) x := (hIn x).1 hI.
have [b [hb hB]] := (norm_domain_interior_neighbourhood NX (interior (unp A : set S)) x).2
  (open_nbhs_nbhs (conj (open_interior _) hi)).
pose t := Num.min (r*N v) b/2.
have hm : 0<Num.min (r*N v) b by rewrite lt_min hrN hb.
have ht : 0<t by rewrite /t divr_gt0 ?ltr0n.
have htB : t<Num.min (r*N v) b.
  rewrite /t ltr_pdivrMr ?ltr0n //.
  lra.
move: htB; rewrite lt_min=> /andP [htR htB].
have hBall : metric_closed_ball x t `<=` [set z | unp A z /\ 0<fine (D A z) /\ norm_domain_interior N (unp A) z].
  move=> z hz.
  change (is_true (N (x-z)<=t)) in hz.
  have hDist : N (z-x)<=t by rewrite (real_seminorm_subtract NX.1).
  have hZI : norm_domain_interior N (unp A) z.
    apply/(hIn z).
    have hh := hB (z-x) (le_lt_trans hDist htB).
    by rewrite addrC subrK in hh.
  change (unp A z /\ 0<fine (D A z) /\ norm_domain_interior N (unp A) z).
  split; first exact (norm_domain_interior_member NX hZI).
  split=> //.
  have hLip := @federer1959_4_8_1_distance_lipschitz R n A hC hA x z.
  rewrite hD in hLip.
  have hUp := le_trans (ler_norm _) (le_trans hLip hz).
  change (is_true (r*N v-fine (D A z)<=t)) in hUp.
  lra.
have hNext := @federer1959_nearest_ray_local_step R n A x a t hC ht hQ
  (ltac:(by rewrite hD)) hBall.
pose s := t*(N v)^-1.
have hs : 0<s by rewrite /s mulr_gt0 ?invr_gt0.
rewrite hG scalerA -/s /x -addrA -scalerDl in hNext.
have hSup : ((r+s)%:E<=federer1959_ray_endpoint A a v)%E.
  apply: ereal_sup_ubound; by exists (r+s).
move: hSup; rewrite hEnd lee_fin=> hContradiction; lra.
Qed.
End NearestRayEndpoint.
