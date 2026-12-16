(** MK2, Corollary 3.17. The smaller closed ball tangent at a
    lies in the larger open ball except for their common point a. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities RealNormUP HilbertFormCompactness CircularHalfPeriodLower.
From Federer1959 Require Import NearestPointDisplacements.
From MK2 Require Import PositiveCosineZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ReachBallGeometry.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).

Lemma mk2_internally_tangent_ball_exclusion (a b nu : E) (d rho : R) :
  0 < d -> d < rho -> N nu = 1 -> b != a ->
  N (a+d*:nu-b) <= d -> N (a+rho*:nu-b) < rho /\ N (b-a) < 2*rho.
Proof.
move=> hd hDr hNu hBa hSmall.
have hR := lt_trans hd hDr.
have hRadius r (hr : 0 <= r) : N (r*:nu)=r.
  by rewrite (real_seminorm_scale hN.1) (ger0_norm hr) hNu mulr1.
have hNormD : N (d*:nu)=d := hRadius _ (ltW hd).
have hNormR : N (rho*:nu)=rho := hRadius _ (ltW hR).
have hQ := @federer1959_displacement_square R n a b (d*:nu).
rewrite hNormD in hQ.
have hSmallSquare : N (a+d*:nu-b)^+2 <= d^+2.
  by rewrite ler_pXn2r ?nnegrE ?inner_norm_nonnegative ?(ltW hd).
have hQbound : N (b-a)^+2 <= 2*P (d*:nu) (b-a) by lra.
have hSqrPos : 0 < N (b-a)^+2.
  by rewrite exprn_gt0 ?inner_norm_gt0 ?subr_eq0.
have hPair : 0 < P nu (b-a).
  have hp := lt_le_trans hSqrPos hQbound.
  rewrite (bilZl (inner_bilinear hP)) in hp.
  have hp' : 0 < 2*(d*P nu (b-a)) := hp.
  by move: hp'; rewrite (pmulr_rgt0 _ (ltr0n R 2)) (pmulr_rgt0 _ hd).
have hPairStrict : 2*P (d*:nu) (b-a) < 2*P (rho*:nu) (b-a).
  rewrite !(bilZl (inner_bilinear hP)).
  change (2*(d*P nu (b-a)) < 2*(rho*P nu (b-a))).
  by rewrite (ltr_pM2l (ltr0n R 2)) (ltr_pM2r hPair).
have hBig := @federer1959_displacement_square R n a b (rho*:nu).
rewrite hNormR in hBig.
have hBigSquare : N (a+rho*:nu-b)^+2 < rho^+2.
  have h := le_lt_trans hQbound hPairStrict; lra.
have hOpen : N (a+rho*:nu-b) < rho.
  by move: hBigSquare; rewrite ltr_pXn2r ?nnegrE ?inner_norm_nonnegative ?(ltW hR).
split; first exact hOpen.
have hStep : b-a = -(a+rho*:nu-b) + rho*:nu.
  by rewrite opprB opprD addrA addrNK.
rewrite hStep; apply: le_lt_trans (inner_norm_triangle hP _ _) _.
by rewrite inner_normN hNormR mulr_natl mulr2n ltrD2r.
Qed.

Lemma mk2_two_sqrt_two_lt_pi : (2*Num.sqrt 2 < @mk2_pi R).
Proof.
have hPi : (3:R) <= @mk2_pi R by rewrite mk2_piE; exact: circular_half_period_at_least_three.
apply: lt_le_trans _ hPi.
have hNonneg : 0 <= 2*Num.sqrt (2:R) by rewrite mulr_ge0 ?sqrtr_ge0 ?ler0n.
have hSquare : (2*Num.sqrt (2:R))^+2 < (3:R)^+2.
  rewrite exprMn (sqr_sqrtr (ler0n R 2)); lra.
by move: hSquare; rewrite ltr_pXn2r ?nnegrE ?hNonneg ?ler0n.
Qed.
End ReachBallGeometry.
