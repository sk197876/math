(** Federer (1959), supporting 4.8(11), p. 439. Extend the
    nearest-point ray at a nearby point by a fixed distance
    while its segment stays inside the uniqueness domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP RealNormUP HilbertFormCompactness
  NormDifferentialUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Federer1959 Require Import NearestDistanceGradient NearestRayContinuation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestNormalExtendedPoint.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach_at R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation unp := (@federer1959_unp R n).

Lemma federer1959_nearby_normal_extension (A : set E) (a u : E) (r t : R) :
  closed A -> 0<r -> 0<t -> ((t*N u+r)%:E<reach A a)%E ->
  let x := a+t*:u in
  0<fine (D A x) ->
  exists w : E, N w=r /\ fine (D A (x+w))=fine (D A x)+r.
Proof.
move=> hC hr ht hBall x hPos.
have hx : x-a=t*:u by rewrite /x [a+t*:u]addrC addrK.
have hNx : N (x-a)=t*N u by rewrite hx (real_seminorm_scale NX.1) (ger0_norm (ltW ht)).
have hX : unp A x.
  apply: (norm_domain_interior_member NX (@federer1959_reach_at_interior R n A a x _)).
  rewrite hNx.
  apply: le_lt_trans _ hBall.
  by rewrite lee_fin lerDl; exact: ltW hr.
pose p := npp A x.
pose s := fine (D A x).
pose v := federer1959_distance_gradient A x.
have hS := federer1959_nearest_point_specification hX.
have hPp := inner_nearest_member_law hS.1.
have hv := @federer1959_distance_gradient_norm R n A x hX hPos.
have hp : p+s*:v=x.
  rewrite /v /federer1959_distance_gradient -/p -/s scalerA mulfV ?scale1r ?gt_eqF //.
  by rewrite addrC subrK.
have h0 : federer1959_unique_nearest A (p+s*:v) p by rewrite hp.
have hI q : s<=q -> q<=s+r -> norm_domain_interior N (unp A) (p+q*:v).
  move=> hsQ hQr.
  apply: (@federer1959_reach_at_interior R n A a).
  apply: le_lt_trans _ hBall; rewrite lee_fin.
  have he : p+q*:v-a=(x-a)+(q-s)*:v.
    rewrite -hp scalerBl [p+s*:v-a]addrAC [q*:v-s*:v]addrC.
    by rewrite addrA addrK addrAC.
  rewrite he.
  have hB := inner_norm_triangle hP (x-a) ((q-s)*:v).
  have hQ : 0<=q-s by rewrite subr_ge0.
  rewrite hNx (real_seminorm_scale NX.1) hv mulr1 (ger0_norm hQ) in hB.
  lra.
have hNext := @federer1959_nearest_ray_through_interior R n A p v s (s+r) hC hv hPos
  (ltac:(by rewrite lerDl; exact: ltW hr)) h0 hI.
pose w := r*:v.
have hw : N w=r by rewrite /w (real_seminorm_scale NX.1) hv mulr1 (ger0_norm (ltW hr)).
have he : x+w=p+(s+r)*:v by rewrite scalerDl addrA hp.
have hD := (@federer1959_distance_nearest R n A (p+(s+r)*:v) p hPp).2 hNext.1.
exists w; split=> //.
rewrite he hD.
change (N (p+(s+r)*:v-p)=s+r).
by rewrite [p+(s+r)*:v]addrC addrK (real_seminorm_scale NX.1) hv mulr1
  (ger0_norm (addr_ge0 (ltW hPos) (ltW hr))).
Qed.
End NearestNormalExtendedPoint.
