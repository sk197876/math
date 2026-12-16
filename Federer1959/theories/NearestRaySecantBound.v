(** Federer (1959), 4.8(7), pp. 434 and 437–438.
    Continue the ray from the nearest point to any finite radius
    below its local reach. Apply the squared chord comparison
    along that ray and take the finite-radius endpoint bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP InnerNormalization.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From Federer1959 Require Import NearestRayContinuation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestRaySecantBound.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation reach := (@federer1959_reach_at R n).

Lemma federer1959_4_8_7_nearest_secant_bound (A : set E) (x a b : E) (t : R) :
  closed A -> federer1959_unique_nearest A x a -> A b -> 0<t ->
  (t%:E<=reach A a)%E ->
  2*t*P (x-a) (b-a)<=N (x-a)*N (b-a)^+2.
Proof.
move=> hc hNear hb ht hReach.
pose w := x-a.
change (2*t*P w (b-a)<=N w*N (b-a)^+2).
case: (eqVneq w 0)=> [->|hw].
  by rewrite inner_norm0 (bil0l (inner_bilinear hP)) mulr0 mul0r.
have hw0 : 0<N w by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
have hwB : 0<=N w*N (b-a)^+2 := mulr_ge0 (ltW hw0) (sqr_ge0 _).
case: (leP (P w (b-a)) 0)=> hDot.
  exact: le_trans (mulr_ge0_le0 (mulr_ge0 (ler0n R 2) (ltW ht)) hDot) hwB.
apply: contraT; rewrite -ltNge=> hBad.
pose s := (N w*N (b-a)^+2)/(2*P w (b-a)).
have hDen : 0<2*P w (b-a) by rewrite mulr_gt0 ?ltr0n.
have hS0 : 0<=s := divr_ge0 hwB (ltW hDen).
have hST : s<t.
  rewrite /s ltr_pdivrMr //.
  have he : t*(2*P w (b-a)) = 2*t*P w (b-a) by ring.
  by rewrite he.
pose r := (s+t)/2.
have hr : 0<r by rewrite /r divr_gt0 ?ltr0n //; lra.
have hsR : s<r by rewrite /r ltr_pdivlMr ?ltr0n //; lra.
have hrT : r<t by rewrite /r ltr_pdivrMr ?ltr0n //; lra.
have hR : (r%:E<reach A a)%E by apply: lt_le_trans _ hReach; rewrite lte_fin.
pose v := inner_normalize hP w.
have hv := @inner_normalize_norm R _ P hP w hw.
have hW : N w*:v=w := @inner_normalizeK R _ P hP w hw.
have hX : a+N w*:v=x by rewrite hW /w addrC subrK.
have hS : federer1959_unique_nearest A (a+N w*:v) a by rewrite hX.
have hNew := @federer1959_nearest_ray_to_reach R n A a v (N w) r hc hv hw0 hS (ltW hr) hR.
have hComp := (federer1959_nearest_displacementsP (r*:v) (inner_nearest_member_law hNear.1)).1 hNew.1 b hb.
rewrite federer1959_displacement_weak_halfspace (bilZl (inner_bilinear hP)) in hComp.
change (is_true (2*(r*P v (b-a))<=N (b-a)^+2)) in hComp.
have hPW : P w (b-a)=N w*P v (b-a).
  by rewrite -{1}hW (bilZl (inner_bilinear hP)).
have hProd := ler_wpM2l (ltW hw0) hComp.
have hGood : 2*r*P w (b-a)<=N w*N (b-a)^+2.
  by rewrite hPW; nra.
have he : r*(2*P w (b-a)) = 2*r*P w (b-a) by ring.
move: hsR; rewrite /s ltr_pdivrMr // he=> hFail.
by move: (lt_le_trans hFail hGood); rewrite ltxx.
Qed.
Lemma federer1959_4_8_7_infinite_reach_secant (A : set E) (x a b : E) :
  closed A -> federer1959_unique_nearest A x a -> A b ->
  (reach A a = +oo)%E -> P (x-a) (b-a)<=0.
Proof.
move=> hc hNear hb hR.
case: (leP (P (x-a) (b-a)) 0)=> // hPos.
pose q := N (x-a)*N (b-a)^+2.
pose w := P (x-a) (b-a).
have hQ : 0<=q := mulr_ge0 (inner_norm_nonnegative hP _) (sqr_ge0 _).
have hw : 0<w := hPos.
have hd : 0<2*w by rewrite mulr_gt0 ?ltr0n.
pose t := q/(2*w)+1.
have ht : 0<t by have hQ0 := divr_ge0 hQ (ltW hd); rewrite /t; lra.
have hB := @federer1959_4_8_7_nearest_secant_bound A x a b t hc hNear hb ht
  (ltac:(by rewrite hR leey)).
change (is_true (2*t*w<=q)) in hB.
have hE : (q/(2*w))*(2*w)=q by rewrite divfK ?gt_eqF.
have hExpand : 2*t*w=q+2*w.
  have he : 2*t*w=(q/(2*w))*(2*w)+2*w by rewrite /t; ring.
  by rewrite he hE.
rewrite hExpand in hB.
have hBad : q<q+2*w by rewrite ltrDl.
by move: (lt_le_trans hBad hB); rewrite ltxx.
Qed.
End NearestRaySecantBound.
