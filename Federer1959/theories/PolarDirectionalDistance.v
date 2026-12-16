(** Federer (1959), 4.8(11), pp. 435 and 438–439.
    Use compactness of the extended unit normal displacements to
    contradict a positive upper directional distance quotient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP RealNormUP
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact NormMetricContinuity
  EllipticCompactSubsequence ExtendedRealReciprocalBounds NormDifferentialUP.
From Federer1959 Require Import ReachDefinition DistanceLipschitz NearestPointDisplacements.
From Federer1959 Require Import NearestDistanceGradient NearestRayContinuation
  NearestNormalExtendedPoint NearestNormalSecantEstimate TangentConeDistanceLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolarDirectionalDistance.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach_at R n).
Local Notation unp := (@federer1959_unp R n).

Theorem federer1959_4_8_11_polar_directional_distance (A : set E) (a u : E) (r : R) :
  closed A -> A a -> 0<r -> (r%:E<reach A a)%E ->
  (forall v : E, N v=r -> federer1959_unique_nearest A (a+v) a -> P u v<=0) ->
  forall e : R, 0<e -> exists c : R, 0<c /\
    forall t : R, 0<t -> t<c -> fine (D A (a+t*:u))<t*e.
Proof.
move=> hc ha hr hR hPol e he.
have hA : A !=set0 by exists a.
have hU := inner_norm_nonnegative hP u.
have [_ [b hb <-] hbr] := ereal_sup_gt hR.
have hBr : r<b by move: hbr; rewrite lte_fin.
have hReachB : (b%:E<=reach A a)%E by apply: ereal_sup_ubound; exists b.
pose c := (b-r)/(1+N u).
have hC : 0<c by rewrite /c divr_gt0 ?subr_gt0 //; lra.
have hSmall t (ht : 0<t) (htC : t<c) : ((t*N u+r)%:E<reach A a)%E.
  apply: lt_le_trans _ hReachB; rewrite lte_fin.
  have hT : t*(1+N u)<b-r.
    move: htC; rewrite /c ltr_pdivlMr //; lra.
  nra.
apply: contrapT=> hNo.
have hBad (eta : R) (hEta : 0<eta) :
    exists t, 0<t /\ t<eta /\ t*e<=fine (D A (a+t*:u)).
  apply: contrapT=> hN; apply: hNo.
  exists eta; split=> // t ht htEta.
  rewrite ltNge; apply/negP=> hToo.
  by apply: hN; exists t; split=> //; split.
pose bnd (j : nat) := Num.min c ((j.+1%:R:R)^-1).
have hBounds j : 0<bnd j by rewrite /bnd lt_min hC invr_gt0 ltr0n.
have [t hT] := choice (fun j=>hBad (bnd j) (hBounds j)).
have ht j : 0<t j := (hT j).1.
have htB j : t j<c /\ t j<(j.+1%:R:R)^-1.
  by move: (hT j).2.1; rewrite /bnd lt_min=> /andP [].
pose F (j : nat) : E := a+t j*:u.
have hD j : t j*e<=fine (D A (F j)) := (hT j).2.2.
have hd0 j : 0<fine (D A (F j)) := lt_le_trans (mulr_gt0 (ht j) he) (hD j).
have [w hW] := choice (fun j=>@federer1959_nearby_normal_extension R n A a u r (t j)
  hc hr (ht j) (hSmall (t j) (ht j) (htB j).1) (hd0 j)).
pose K := metric_closed_ball (0:E) r.
have hK : compact K := @euclidean_closed_metric_ball_compact R n 0 r.
have hwK j : K (w j).
  by change (N (0-w j)<=r); rewrite sub0r inner_normN (hW j).1.
have [s [v [hs hLim]]] := @compact_metric_sequence_subsequence R E K w hK hwK.
have hsL j : (j<=s j)%N.
  elim: j=> [|k hi]; first exact: leq0n.
  have hStep : (k.+1 <= (s k).+1)%N by rewrite ltnS.
  exact: leq_trans hStep (hs k).
have hJoint (d : R) (hd : 0<d) :
    exists j, t (s j)<d /\ N (v-w (s j))<d.
  have [j hj] := positive_reciprocal_nat_small hd.
  have hNb : nbhs v [set w0 : E | mdist v w0<d].
    apply: (metricType_numDomainType.nbhs_mdistP v _).2.
    by exists d.
  have [k _ hk] := hLim _ hNb.
  pose i := maxn j k.
  exists i; split.
  - have hJS : (j<=s i)%N := leq_trans (leq_maxl j k) (hsL i).
    have hRec : ((s i).+1%:R:R)^-1 <= (j.+1%:R:R)^-1.
      pose J := (j.+1%:R:R).
      pose K0 := ((s i).+1%:R:R).
      have hN : J<=K0 by rewrite /J /K0 ler_nat.
      have h1 : 0<J by rewrite /J ltr0n.
      have h2 : 0<K0 by rewrite /K0 ltr0n.
      have hp0 : 0<J*K0 := mulr_gt0 h1 h2.
      have he1 : J*K0*K0^-1=J by rewrite -mulrA mulfV ?mulr1 ?gt_eqF.
      have he2 : J*K0*J^-1=K0 by rewrite [J*K0]mulrC -mulrA mulfV ?mulr1 ?gt_eqF.
      change (K0^-1<=J^-1).
      by rewrite -(ler_pM2l hp0) he1 he2.
    exact: lt_trans (htB (s i)).2 (le_lt_trans hRec hj).
  - exact: hk i (leq_maxr j k).
have hSphere : N v=r.
  case: (eqVneq (N v) r)=> // hNe.
  have hp : 0<`|N v-r| by rewrite normr_gt0 subr_eq0.
  have [j [_ hj]] := hJoint _ hp.
  have hB := @real_norm_change_bound R _ N NX v (w (s j)).
  rewrite (hW (s j)).1 in hB.
  by move: (le_lt_trans hB hj); rewrite ltxx.
have hUpper j : fine (D A (F j))<=t j*N u.
  have hB := federer1959_fine_distance_upper (F j) hc ha.
  have hEq : F j-a=t j*:u by rewrite /F [a+_]addrC addrK.
  by rewrite hEq (real_seminorm_scale NX.1) (ger0_norm (ltW (ht j))) in hB.
have hLimD : fine (D A (a+v))=r.
  case: (eqVneq (fine (D A (a+v))) r)=> // hNe.
  pose g := `|fine (D A (a+v))-r|.
  have hG : 0<g by rewrite /g normr_gt0 subr_eq0.
  pose eta := g/(1+2*N u).
  have hDen : 0<1+2*N u by lra.
  have hEta : 0<eta by rewrite /eta divr_gt0.
  have [j [hj hV]] := hJoint _ hEta.
  pose i := s j.
  pose z : E := F i+w i.
  have hZ : (a+v)-z=(v-w i)-t i*:u.
    rewrite /z /F -[a+t i*:u+w i]addrA opprD addrACA addrN add0r opprD.
    by rewrite [-(t i*:u)+(-w i)]addrC addrA.
  have hLip := @federer1959_4_8_1_distance_lipschitz R n A hc hA (a+v) z.
  have hErr : N ((a+v)-z)<=N (v-w i)+t i*N u.
    rewrite hZ.
    have hB := inner_norm_triangle hP (v-w i) (- (t i*:u)).
    by rewrite inner_normN (real_seminorm_scale NX.1) (ger0_norm (ltW (ht i))) in hB.
  have hIdentity : fine (D A (a+v))-r =
       (fine (D A (a+v))-fine (D A z))+(fine (D A z)-r) by rewrite addrA subrK.
  have hDz : fine (D A z)-r=fine (D A (F i)).
    by rewrite /z (hW i).2 addrK.
  have hB : g<=N (v-w i)+2*(t i*N u).
    rewrite /g hIdentity; apply: le_trans (ler_normD _ _) _.
    rewrite hDz (ger0_norm (ltW (hd0 i))).
    have hbnd := lerD (le_trans hLip hErr) (hUpper i).
    lra.
  have hEtaE : eta*(1+2*N u)=g by rewrite /eta divfK ?gt_eqF.
  have hTSmall : t i*N u<=eta*N u := ler_wpM2r hU (ltW hj).
  have hGt : g<eta*(1+2*N u).
    change (is_true (N (v-w i)<eta)) in hV.
    nra.
  by move: hGt; rewrite hEtaE ltxx.
have hN : federer1959_unique_nearest A (a+v) a.
  have hF := @federer1959_4_8_1_distance_finite R n A hc hA (a+v).
  have hEq : D A (a+v)=(N (a+v-a))%:E by rewrite -(fineK hF) hLimD [a+v]addrC addrK hSphere.
  have hNear := (@federer1959_distance_nearest R n A (a+v) a ha).1 hEq.
  have hI : norm_domain_interior N (unp A) (a+v).
    apply: (@federer1959_reach_at_interior R n A a).
    by rewrite [a+v]addrC addrK hSphere.
  have [p [hPp hUnique]] := norm_domain_interior_member NX hI.
  split=> // z hz; by rewrite (hUnique z hz) (hUnique a hNear).
have hPP : P u v<=0 := hPol v hSphere hN.
pose eta := r*e/(1+N u^+2+2*N u).
have hDen : 0<1+N u^+2+2*N u by have := sqr_ge0 (N u); nra.
have hEta : 0<eta by rewrite /eta divr_gt0 ?mulr_gt0.
have [j [htj hwj]] := hJoint _ hEta.
pose i := s j.
have hPair : P u (w i)<=N u*N (v-w i).
  have hB := inner_cauchy_upper hP u (w i-v).
  rewrite (bilBr (inner_bilinear hP)) (real_seminorm_subtract NX.1 (w i) v) in hB.
  lra.
have hSec := @federer1959_normal_displacement_secant_bound R n A a u (w i) r (t i)
  hc ha hr (ht i) (hW i).1 (hW i).2.
have hLow := ler_wpM2l (ltW (mulr_gt0 (ltr0n R 2) hr)) (hD i).
have hBQ : 2*r*e<=t i*N u^+2+2*P u (w i).
  have hB := le_trans hLow hSec.
  have hEq : t i*(2*r*e)<=t i*(t i*N u^+2+2*P u (w i)).
    nra.
  by move: hEq; rewrite ler_pM2l.
have hEq : eta*(1+N u^+2+2*N u)=r*e by rewrite /eta divfK ?gt_eqF.
have hrE := mulr_gt0 hr he.
change (is_true (t i<eta)) in htj.
change (is_true (N (v-w i)<eta)) in hwj.
nra.
Qed.
End PolarDirectionalDistance.
