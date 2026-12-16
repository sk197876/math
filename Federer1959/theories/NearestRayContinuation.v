(** Federer (1959), supporting 4.8(7), p. 438.
    Continue an already realised ray up to the reach at its base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP
  NormDifferentialUP NormMetric HilbertFormCompactness MetricClosedBalls CoveringFamilyUP RealNormUP
  NormBoundedLinearTopology InnerNormTopologyAdapters.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Federer1959 Require Import NearestRayEndpoint.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestRayContinuation.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation S := (real_norm_metric_space NX).
Local Notation unp := (@federer1959_unp R n).
Local Notation reach := (@federer1959_reach_at R n).
Local Notation endpt := (@federer1959_ray_endpoint R n).

Lemma federer1959_reach_at_interior (A : set E) (a x : E) :
  ((N (x-a))%:E<reach A a)%E -> norm_domain_interior N (unp A) x.
Proof.
move=> hx.
have [_ [r hr <-] hR] := ereal_sup_gt hx.
pose B := metric_open_ball a r.
have hB : B `<=` unp A.
  move=> b hb; apply: hr.
  by rewrite ballEmdist.
have hOpen : open (B : set S).
  apply/(inner_norm_openP hP).
  exact: metric_open_ball_open.
have hxb : B x.
  change (N (a-x)<r).
  rewrite (real_seminorm_subtract NX.1).
  by move: hR; rewrite lte_fin.
have hNb := (norm_domain_interior_neighbourhood NX B x).2 (open_nbhs_nbhs (conj hOpen hxb)).
have [e [he hV]] := hNb.
exists e; split=> // u hu.
exact: hB _ (hV u hu).
Qed.

Lemma federer1959_ray_endpoint_ge_reach (A : set E) (a v : E) (s : R) :
  closed A -> N v = 1 -> 0<s -> federer1959_unique_nearest A (a+s*:v) a ->
  (reach A a<=endpt A a v)%E.
Proof.
move=> hc hv hs hS.
have h0 : (s%:E<=endpt A a v)%E by apply: ereal_sup_ubound; exists s.
apply: contraT; rewrite -ltNge=> hLt.
have hFin : endpt A a v \is a fin_num.
  rewrite (ge0_fin_numE (le_trans (ltW (lte_tofin hs)) h0)); exact: lt_le_trans hLt (leey _).
pose r := fine (endpt A a v).
have hEq : endpt A a v=r%:E := esym (fineK hFin).
have hr : 0<r by move: (lt_le_trans (lte_tofin hs) h0); rewrite hEq lte_fin.
have hNorm : N (a+r*:v-a)=r.
  rewrite [a+r*:v]addrC addrK (real_seminorm_scale NX.1) hv mulr1 (ger0_norm (ltW hr)).
  by [].
have hX : norm_domain_interior N (unp A) (a+r*:v).
  apply: (@federer1959_reach_at_interior A a).
  by rewrite hNorm -hEq.
exfalso.
exact (@federer1959_4_8_6_ray_endpoint R n A a v r hc
  (inner_nearest_member_law hS.1) hr hEq hX).
Qed.

Lemma federer1959_nearest_ray_before_endpoint (A : set E) (a v : E) (t : R) :
  A a -> 0<=t -> (t%:E<endpt A a v)%E ->
  norm_domain_interior N (unp A) (a+t*:v) -> federer1959_unique_nearest A (a+t*:v) a.
Proof.
move=> ha ht hT hI.
have [_ [q hQ <-] hLt] := ereal_sup_gt hT.
have htq : t<q by move: hLt; rewrite lte_fin.
have hN : is_inner_nearest hP (a+t*:v) A a.
  apply/(federer1959_nearest_displacementsP (t*:v) ha)=> b hb.
  rewrite federer1959_displacement_weak_halfspace (bilZl (inner_bilinear hP)).
  case: (leP (P v (b-a)) 0)=> hB.
  - exact: le_trans (mulr_ge0_le0 (ler0n R 2) (mulr_ge0_le0 ht hB)) (sqr_ge0 _).
  - have hQb := (federer1959_nearest_displacementsP (q*:v) ha).1 hQ.1 b hb.
    rewrite federer1959_displacement_weak_halfspace (bilZl (inner_bilinear hP)) in hQb.
    exact: le_trans (ler_wpM2l (ler0n R 2) (ler_wpM2r (ltW hB) (ltW htq))) hQb.
have [b [hB hUnique]] := norm_domain_interior_member NX hI.
split=> // q' hq'; by rewrite (hUnique q' hq') (hUnique a hN).
Qed.

Lemma federer1959_nearest_ray_to_reach (A : set E) (a v : E) (s t : R) :
  closed A -> N v = 1 -> 0<s -> federer1959_unique_nearest A (a+s*:v) a ->
  0<=t -> (t%:E<reach A a)%E -> federer1959_unique_nearest A (a+t*:v) a.
Proof.
move=> hC hv hs hS ht hT.
have ha := inner_nearest_member_law hS.1.
have hE := federer1959_ray_endpoint_ge_reach hC hv hs hS.
have hD : N (a+t*:v-a)=t.
  by rewrite [a+t*:v]addrC addrK (real_seminorm_scale NX.1) hv mulr1 (ger0_norm ht).
have hI : norm_domain_interior N (unp A) (a+t*:v).
  apply: (@federer1959_reach_at_interior A a).
  by rewrite hD.
exact: (federer1959_nearest_ray_before_endpoint ha ht (lt_le_trans hT hE) hI).
Qed.

Lemma federer1959_nearest_ray_through_interior (A : set E) (a v : E) (s t : R) :
  closed A -> N v = 1 -> 0<s -> s<=t -> federer1959_unique_nearest A (a+s*:v) a ->
  (forall q, s<=q -> q<=t -> norm_domain_interior N (unp A) (a+q*:v)) ->
  federer1959_unique_nearest A (a+t*:v) a.
Proof.
move=> hC hv hs hst hS hT.
have ha := inner_nearest_member_law hS.1.
have hPos : (s%:E<=endpt A a v)%E by apply: ereal_sup_ubound; exists s.
have hB : (t%:E<endpt A a v)%E.
  apply: contraT; rewrite -leNgt=> hEnd.
  have hFin : endpt A a v \is a fin_num.
    rewrite (ge0_fin_numE (le_trans (ltW (lte_tofin hs)) hPos)).
    exact: le_lt_trans hEnd (ltry _).
  pose b := fine (endpt A a v).
  have hb : endpt A a v=b%:E := esym (fineK hFin).
  have hsB : s<=b by move: hPos; rewrite hb lee_fin.
  have hbT : b<=t by move: hEnd; rewrite hb lee_fin.
  exfalso.
  exact (@federer1959_4_8_6_ray_endpoint R n A a v b hC ha (lt_le_trans hs hsB) hb (hT b hsB hbT)).
exact: (federer1959_nearest_ray_before_endpoint ha (le_trans (ltW hs) hst) hB (hT t hst (lexx _))).
Qed.
End NearestRayContinuation.
