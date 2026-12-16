(** MK2, Corollary 3.17, the consequence (1) of Theorem 3.12: a
    curve with unit speed on an interval of length at most pi rho,
    with acceleration at most 1/rho and initial velocity orthogonal
    to nu, stays outside the open ball of radius rho about its
    initial point plus rho nu. As in the manuscript, Theorem 3.12 is
    applied to [ [0,L/rho] \ni t |-> (f(rho t) - f(0))/rho ]. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerProductUP HilbertFormCompactness
  RealNormUP RelativeClassUP.
From MK2 Require Import PositiveCosineZero IntervalDerivative BendingCurves BendingParameterChange
  GeodesicRescaledCurve BendingFullScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachBendingScale.
Variables (R : realType) (n : nat).
Local Notation U := R^o.
Local Notation V := (R_n R n).
Local Notation hV := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hV).
Local Notation hN := (inner_norm_real_norm hV).
Local Notation E := (inner_metric_space hV).
Local Notation S := (fun z:U=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation rel := (@norm_class_relative R U V S N GS hN).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation pi := (@mk2_pi R).

(** The display (1) in the proof of Corollary 3.17. *)
Lemma mk2_3_17_bending_unit_speed (f : U->V) (nu : E) L rho :
  0<L -> 0<rho -> L<=pi*rho ->
  rel `[0,L] `[0,L] f 2%N ->
  (forall z, (`[0,L]:set U) z -> N (D 0 L f z) = 1 /\ N (D 0 L (D 0 L f) z)<=rho^-1) ->
  N nu = 1 -> B (D 0 L f 0) nu = 0 ->
  forall t, (`[0,L]:set U) t -> ~ ball (f 0+rho*:nu : E) rho (f t).
Proof.
move=> hL hR hLen hClass hRates hNu hOrth t ht hBad.
pose ell := L/rho.
have hEll : 0<ell by rewrite /ell divr_gt0.
have hInvR : 0<rho^-1 by rewrite invr_gt0.
have hElPi : ell<=pi by rewrite /ell ler_pdivrMr.
have hEnd : rho*ell = L by rewrite /ell; field; rewrite gt_eqF.
have hMap z (hz : (`[0,ell]:set U) z) : (`[0,L]:set U) (rho*z+0).
  move/andP: hz=> [hz0 hz1].
  change (0<=rho*z+0<=L).
  rewrite addr0; apply/andP; split; first by rewrite mulr_ge0 ?(ltW hR).
  by rewrite -hEnd (ler_wpM2l (ltW hR)).
have [hc hDer] := @mk2_bending_affine_parameter_fields R n 0 L 0 ell 0 rho f hL hEll hClass hMap.
pose b (z:U) := f (rho*z+0)-f 0.
pose F (z:U) := rho^-1 *: b z.
have [hF hFDer] := @mk2_compact_curve_target_scale R n 0 ell b rho^-1 hEll hc.
have hF0 : F 0=0 by rewrite /F /b mulr0 !addr0 subrr scaler0.
have hScale : rho^-1*rho = 1 by rewrite mulVf ?gt_eqF.
have hScale2 : rho^-1*(rho*rho)*rho^-1 = 1 by field; rewrite gt_eqF.
have hFD z (hz : (`[0,ell]:set U) z) :
    N (D 0 ell F z) = 1 /\ N (D 0 ell (D 0 ell F) z)<=1.
  have [h1 h2] := hFDer z hz.
  have [h3 h4] := hDer z hz.
  have [hV hA2] := hRates _ (hMap z hz).
  rewrite h1 h2 h3 h4 !scalerA.
  have hVp : 0<=rho^-1*rho by rewrite mulr_ge0 ?ltW.
  have hAp : 0<=rho^-1*(rho*rho) := mulr_ge0 (ltW hInvR) (mulr_ge0 (ltW hR) (ltW hR)).
  rewrite !(real_seminorm_scale hN.1) (ger0_norm hVp) (ger0_norm hAp) hV hScale.
  split; first by rewrite mulr1.
  have hb := ler_wpM2l hAp hA2.
  rewrite hScale2 in hb.
  exact hb.
have hz0 : (`[0,ell]:set U) 0 by change (is_true ((0:R)<=0<=ell)); rewrite lexx (ltW hEll).
pose s := t/rho.
have /andP [ht0 ht1] : 0<=t<=L := ht.
have hs0 : 0<=s by exact: divr_ge0 ht0 (ltW hR).
have hsL : s<=ell by rewrite /s /ell ler_pM2r ?invr_gt0.
have hs : (`[0,ell]:set U) s by change (is_true (0<=s<=ell)); rewrite hs0 hsL.
have hN0 : B (D 0 ell F 0) nu = 0.
  rewrite (hFDer 0 hz0).1 (hDer 0 hz0).1 !mulr0 !addr0 !scalerA (bilZl (inner_bilinear hV)).
  by change ((rho^-1*rho)*B (D 0 L f 0) nu=0); rewrite hOrth mulr0.
have hOut := @mk2_3_12_bending_curves R n 0 ell F hEll hz0 hF hF0 hFD
  s hs hs0 (le_trans hsL hElPi) nu hNu hN0.
apply: hOut.
have hBad' : N (f 0+rho*:nu-f t)<rho.
  by move: hBad; rewrite ballEmdist /= inner_metric_distanceE.
have hRs : rho*s+0 = t by rewrite /s addr0; field; rewrite gt_eqF.
have hId : nu-F s = rho^-1 *: (f 0+rho*:nu-f t).
  rewrite /F /b hRs !scalerBr scalerDr scalerA mulVf ?gt_eqF // scale1r.
  by rewrite opprB addrCA addrA.
rewrite ballEmdist.
change (N (nu-F s)<1).
rewrite hId (real_seminorm_scale hN.1) (ger0_norm (ltW hInvR)).
have hb : rho^-1*N (f 0+rho*:nu-f t)<rho^-1*rho by rewrite (ltr_pM2l hInvR).
by rewrite mulVf ?gt_eqF in hb.
Qed.
End ReachBendingScale.
