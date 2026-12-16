(** Federer (1959), 4.8(10), pp. 435 and 438. The tangent cone is
    the locus where the lower right limit of the rescaled distance
    is zero. State the latter by positive parameters of arbitrarily
    small size and quotient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP RealNormUP HilbertFormCompactness
  TangentConeUP WhitneyNearestCenters.
From Federer1959 Require Import ReachDefinition DistanceLipschitz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TangentConeDistanceLimit.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).

Lemma federer1959_fine_distance_upper (A : set E) (x b : E) :
  closed A -> A b -> fine (D A x)<=N (x-b).
Proof.
move=> hc hb.
have ha : A !=set0 by exists b.
have hFin := @federer1959_4_8_1_distance_finite R n A hc ha x.
by move: (federer1959_distance_upper x hb); rewrite -(fineK hFin) lee_fin.
Qed.

Theorem federer1959_4_8_10_tangent_distance_liminf (A : set E) (a u : E) :
  closed A -> A a ->
  (norm_tangent_cone N A a u <->
    forall e eta : R, 0<e -> 0<eta -> exists t : R, 0<t /\ t<eta /\ fine (D A (a+t*:u))<t*e).
Proof.
move=> hC ha.
have hA : A !=set0 by exists a.
split.
- move=> hTan e eta he hEta.
  case: (eqVneq u 0)=> [->|hNe].
    exists (eta/2); split; first by rewrite divr_gt0 ?ltr0n.
    split; first by rewrite ltr_pdivrMr ?ltr0n //; lra.
    rewrite scaler0 addr0.
    have h0 := federer1959_fine_distance_upper a hC ha.
    rewrite subrr inner_norm0 in h0.
    have hp : 0<eta/2 by rewrite divr_gt0 ?ltr0n.
    have hp' : 0<(eta/2)*e := mulr_gt0 hp he.
    exact: le_lt_trans h0 hp'.
  have hN : 0<N u by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
  pose h := Num.min e (Num.min (N u/2) (eta*(N u/2))).
  have hN2 : 0<N u/2 by rewrite divr_gt0 ?ltr0n.
  have hH : 0<h by rewrite /h !lt_min he hN2 (mulr_gt0 hEta hN2).
  have [b [s [hb [hs [hDist hApp]]]]] := hTan h hH.
  have hE : h<=e by rewrite /h ge_min lexx.
  have hU : h<=N u/2 by rewrite /h !ge_min lexx orbT.
  have hEtaU : h<=eta*(N u/2) by rewrite /h !ge_min lexx !orbT.
  pose v := s*:(b-a).
  have hLow : N u/2<N v.
    have hTri := inner_norm_triangle hP v (u-v).
    rewrite addrC subrK (real_seminorm_subtract NX.1 u v) in hTri.
    change (is_true (N (v-u)<h)) in hApp.
    lra.
  pose t := s^-1.
  have ht : 0<t by rewrite /t invr_gt0.
  have hVec : t*:v=b-a by rewrite /t /v scalerA mulVf ?scale1r ?gt_eqF.
  have hBt : N (b-a)=t*N v by rewrite -hVec (real_seminorm_scale NX.1) (ger0_norm (ltW ht)).
  have htE : t<eta.
    have hL : t*(N u/2)<t*N v by rewrite ltr_pM2l.
    rewrite -hBt in hL.
    have hT := lt_le_trans (lt_trans hL hDist) hEtaU.
    by move: hT; rewrite ltr_pM2r.
  exists t; split=> //; split=> //.
  have hUpper := federer1959_fine_distance_upper (a+t*:u) hC hb.
  have hSub : a+t*:u-b=t*:(u-v).
    rewrite scalerBr hVec opprB [a+t*:u]addrC addrA.
    by [].
  rewrite hSub (real_seminorm_scale NX.1) (ger0_norm (ltW ht))
    (real_seminorm_subtract NX.1 u v) in hUpper.
  apply: le_lt_trans hUpper _.
  by rewrite ltr_pM2l //; exact: lt_le_trans hApp hE.
- move=> hLim e he.
  pose eta := e/(1+N u+e).
  have hC0 := inner_norm_nonnegative hP u.
  have hC1 : 0<1+N u+e by lra.
  have hEta : 0<eta by rewrite /eta divr_gt0.
  have [t [ht [htE hClose]]] := hLim e eta he hEta.
  pose x := a+t*:u.
  have [b hNear] := @whitney_nearest_point_exists R n A hC hA x.
  have hb := inner_nearest_member_law hNear.
  have hD := (@federer1959_distance_nearest R n A x b hb).2 hNear.
  have hB : N (x-b)<t*e by move: hClose; rewrite -/x hD.
  have hSub : x-a=t*:u by rewrite /x [a+t*:u]addrC addrK.
  have hNorm : N (x-a)=t*N u by rewrite hSub (real_seminorm_scale NX.1) (ger0_norm (ltW ht)).
  have hB0 : N (b-a)<e.
    have hTri := inner_norm_triangle hP (b-x) (x-a).
    rewrite addrA subrK (real_seminorm_subtract NX.1 b x) hNorm in hTri.
    have hM : t*(1+N u+e)<e by move: htE; rewrite /eta ltr_pdivlMr.
    nra.
  have hInv : 0<t^-1 by rewrite invr_gt0.
  exists b,t^-1; split=> //; split=> //; split=> //.
  have hS : t^-1*:(b-a)-u=t^-1*:(b-x).
    have hIn : b-x=(b-a)-t*:u by rewrite /x opprD addrA.
    by rewrite hIn (scalerBr (t^-1) (b-a) (t*:u)) scalerA mulVf ?scale1r ?gt_eqF.
  rewrite hS (real_seminorm_scale NX.1) (ger0_norm (ltW hInv))
    (real_seminorm_subtract NX.1 b x).
  have hB1 : t^-1*N (x-b)<t^-1*(t*e) by rewrite ltr_pM2l.
  by rewrite mulrA mulVf ?mul1r ?gt_eqF in hB1.
Qed.
End TangentConeDistanceLimit.
