(** MK2, Corollary 3.15. Translate to the initial point,
    normalise the radius and apply Theorem 3.12. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric
  RelativeClassUP GrassmannAbbreviations EuclideanInnerProduct InnerProductUP
  InnerNorm InnerMetric HilbertFormCompactness NormalConeUP TangentConeUP
  EuclideanSubmanifoldUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import PositiveCosineZero BendingCurves BendingParameterChange BendingFullScale
  RelativeIntervalCurve GeodesicCurves NormalFrameShapeDerivative ShapeOperatorContraction.
From MK2 Require Import GeodesicCompactRestriction GeodesicSimilarity
  GeodesicAffineSubmanifold GeodesicRescaledCurve.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GeodesicTangentBall.
Variables (R : realType) (n m : nat).
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation DI := (@mk2_real_interval_derivative R E N hN).
Local Notation rel := (@norm_class_relative R X E NX N hNX hN).
Local Notation form := (@is_local_second_fundamental_form R n).
Local Notation Tan M x := (norm_tangent_cone N M x).
Local Notation Nor M x := (inner_normal_cone N P M x).
Local Notation pi := (@mk2_pi R).

(** The curvature norm in the manuscript is evaluated on the
    unique Allard form on the actual tangent plane. *)
Theorem mk2_3_15_geodesic_leaves_ball (M : set E) (I : set X) (f : X -> E)
    (b : E -> E -> E -> E) (a v : EM) :
  @mk2_3_14_geodesic_curve R n m M I f -> I 0 -> f 0=a -> Nor M a v -> N v != 0 ->
  (forall x, M x -> form M x (b x) /\
    (@mk2_second_fundamental_form_norm R n (Tan M x) (b x) <= ((N v)^-1)%:E)%E) ->
  (forall t, I t -> N (DI I f t)= 1) ->
  forall t, I t -> 0 <= t -> t <= pi*N v -> ~ ball (a+v : EM) (N v) (f t).
Proof.
move=> hGeo hI0 hStart hNormal hv hForm hSpeed t ht ht0 htBound hBall.
pose r := N v.
have hr : 0 < r by rewrite lt_neqAle eq_sym hv inner_norm_nonnegative.
have hTooClose : N (f t-(a+v)) < r.
  have hDist : mdist (f t : EM) (a+v : EM) < r.
    rewrite metric_sym; by move: hBall; rewrite ballEmdist.
  exact: hDist.
have htPos : 0 < t.
  case: (eqVneq t 0)=> [h0|hne]; last by rewrite lt_neqAle eq_sym hne ht0.
  have he : a-(a+v) = -v by rewrite opprD addrA subrr add0r.
  move: hTooClose; by rewrite h0 hStart he -[(-v)]scaleN1r
    (real_seminorm_scale hN.1) normrN1 mul1r /r ltxx.
have [hM [hI [hImage [hRel _]]]] := hGeo.
pose s := r^-1.
pose tau := s*t.
have hs : 0 < s by rewrite /s invr_gt0.
have hsInv : s^-1 = r by rewrite /s invrK.
have hCancel : r*s= 1 by rewrite /s mulfV.
have hCancel' : s*r= 1 by rewrite mulrC hCancel.
have hTau0 : 0 < tau := mulr_gt0 hs htPos.
have hEnd : r*tau=t by rewrite /tau mulrA hCancel mul1r.
have hTauPi : tau <= pi.
  have hh : tau <= s*(pi*r) := ler_wpM2l (ltW hs) htBound.
  by rewrite mulrCA hCancel' mulr1 in hh.
have hT0 : (`[0,tau] : set X) 0 by change ((0:R) <= 0 <= tau); rewrite lexx ltW.
have hTT : (`[0,tau] : set X) tau by change (0 <= tau <= tau); rewrite lexx ltW.
have hMap z : (`[0,tau] : set X) z -> (`[0,t] : set X) (r*z+0).
  move=> /andP [hz0 hzTau]; change (0 <= r*z+0 <= t); rewrite addr0.
  apply/andP; split; first exact: mulr_ge0 (ltW hr) hz0.
  by rewrite -hEnd (ler_pM2l hr).
have [hRelK hK] := @mk2_real_interval_compact_restriction R n I f 0 t hI hRel htPos hI0 ht.
pose F0 (z : X) := f (r*z+0)-f 0.
pose F (z : X) := s*:F0 z.
have [hRel0 hD0] := @mk2_bending_affine_parameter_fields R n 0 t 0 tau 0 r f
  htPos hTau0 hRelK hMap.
have [hRelF hScale] := @mk2_compact_curve_target_scale R n 0 tau F0 s hTau0 hRel0.
have hSource z (hz : (`[0,tau] : set X) z) : I (r*z).
  apply: (hI.2 0 t hI0 ht).
  by rewrite -[r*z]addr0; exact: hMap z hz.
have hFields z (hz : (`[0,tau] : set X) z) :
    D 0 tau F z=DI I f (r*z) /\ D 0 tau (D 0 tau F) z=r*:DI I (DI I f) (r*z).
  have hKz := hK (r*z+0) (hMap z hz).
  have h0z := hD0 z hz.
  have hScalez := hScale z hz.
  change (D 0 tau F z=s*:D 0 tau F0 z /\
    D 0 tau (D 0 tau F) z=s*:D 0 tau (D 0 tau F0) z) in hScalez.
  split.
  - by rewrite hScalez.1 h0z.1 hKz.1 addr0 scalerA hCancel' scale1r.
  - by rewrite hScalez.2 h0z.2 hKz.2 addr0 scalerA mulrA hCancel' mul1r.
pose A (x : E) := s*:x + (- (s*:a)).
pose M' := A @` M.
have hM' := @mk2_affine_dilation_submanifold R n m 2 M (- (s*:a)) s hs hM.
have hF z : F z=A (f (r*z)).
  by rewrite /F /F0 /A addr0 hStart scalerBr.
have hF0 : F 0=0 by rewrite /F /F0 mulr0 add0r subrr scaler0.
have hScaledForm z (hz : (`[0,tau] : set X) z) :
    form M' (F z) (fun u w => r*:b (f (r*z)) u w).
  have hfz := hImage (r*z) (hSource z hz).
  have hf := @mk2_affine_dilation_second_fundamental_form R n M (f (r*z))
    (- (s*:a)) s (b (f (r*z))) hs (hForm _ hfz).1.
  rewrite hsInv in hf.
  by rewrite hF.
have hAcceleration z (hz : (`[0,tau] : set X) z) :
    D 0 tau (D 0 tau F) z=r*:b (f (r*z)) (D 0 tau F z) (D 0 tau F z).
  have hzI := hSource z hz.
  have hEq := @mk2_geodesic_acceleration R n m M I f (r*z) (b (f (r*z)))
    hGeo hzI (hForm _ (hImage _ hzI)).1.
  by rewrite (hFields z hz).2 (hFields z hz).1 hEq.
have hInterval : mk2_nondegenerate_real_interval (`[0,tau] : set X).
  split; first by exists 0,tau; split=> //; split.
  move=> p q /andP [hp0 _] /andP [_ hqt] z /andP [hpz hzq].
  apply/andP; split.
  - exact: le_trans hp0 hpz.
  - exact: le_trans hzq hqt.
have hLocal := (@mk2_real_interval_compact_restriction R n `[0,tau] F 0 tau
    hInterval hRelF hTau0 hT0 hTT).2.
have hScaledGeo : @mk2_3_14_geodesic_curve R n m M' `[0,tau] F.
  have hIn z (hz : (`[0,tau] : set X) z) : M' (F z).
    rewrite hF; exists (f (r*z)); first exact: hImage _ (hSource z hz).
    by [].
  split=> //; split=> //; split=> //; split=> // z hz.
  have [hD hD2] := hLocal z hz.
  exists (fun u w => r*:b (f (r*z)) u w); split; first exact: hScaledForm z hz.
  by rewrite -hD -hD2; exact: hAcceleration z hz.
have hBounds z (hz : (`[0,tau] : set X) z) :
    N (D 0 tau F z)= 1 /\ N (D 0 tau (D 0 tau F) z)<= 1.
  have hzI := hSource z hz.
  have hfz := hImage (r*z) hzI.
  have hVel := @mk2_relative_interval_velocity_tangent R n m M I f hM hI hRel hImage _ hzI.
  have hSpeedZ := hSpeed _ hzI.
  split; first by rewrite (hFields z hz).1.
  pose x := f (r*z).
  pose w := DI I f (r*z).
  have hSup : ((N (b x w w))%:E <= mk2_second_fundamental_form_norm (Tan M x) (b x))%E.
    apply: ereal_sup_ubound; right; exists w,w; by repeat split.
  have hBound := le_trans hSup (hForm _ hfz).2.
  rewrite lee_fin in hBound.
  have hScaledAcceleration := @mk2_geodesic_acceleration R n m M' `[0,tau] F z _
    hScaledGeo hz (hScaledForm z hz).
  have [hD hD2] := hLocal z hz.
  rewrite hD2 hScaledAcceleration -hD (hFields z hz).1
    (real_seminorm_scale hN.1) (ger0_norm (ltW hr)).
  by rewrite -hCancel ler_pM2l.
have hUnit : N (s*:v)= 1 by rewrite (real_seminorm_scale hN.1) (ger0_norm (ltW hs)) hCancel'.
have hTan0 : Tan M a (DI I f 0).
  rewrite -hStart; exact: (@mk2_relative_interval_velocity_tangent R n m M I f hM hI hRel hImage 0 hI0).
have haM : M a by rewrite -hStart; exact: hImage 0 hI0.
have hV0 := (@mk2_submanifold_normal_pairing R n m M a v hM haM).1 hNormal _ hTan0.
have hOrth : P (D 0 tau F 0) (s*:v)=0.
  by rewrite (hFields 0 hT0).1 mulr0 (bilZr (inner_bilinear hP)) hV0 scaler0.
have hExclude := @mk2_3_12_bending_curves R n 0 tau F hTau0 hT0 hRelF hF0 hBounds
  tau hTT (ltW hTau0) hTauPi (s*:v) hUnit hOrth.
apply: hExclude.
have hDist : mdist (F tau : EM) (s*:v : EM) < 1; last first.
  rewrite ballEmdist; change (mdist (s*:v : EM) (F tau : EM) < 1).
  by rewrite metric_sym.
change (N (F tau - s*:v) < 1).
have hDiff : F tau - s*:v = s*:(f t-(a+v)).
  by rewrite /F /F0 hEnd addr0 hStart !scalerBr scalerDr opprD addrA.
rewrite hDiff (real_seminorm_scale hN.1) (ger0_norm (ltW hs)) -hCancel'.
by rewrite ltr_pM2l.
Qed.
End GeodesicTangentBall.
