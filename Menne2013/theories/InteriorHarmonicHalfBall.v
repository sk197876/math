(** Menne (2013), proof of Theorem 3.4, p. 724. Recenter
    the homogeneous estimate at an arbitrary point of the
    half ball, using the original L1 integral as a majorant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric Hom CoveringFamilyUP MetricClosedBalls CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic ClassOneWeakHarmonic
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP.
From Menne2013 Require Import InteriorLoneRestriction InteriorHarmonicGradientEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHarmonicHalfBall.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := (@metric_open_ball R T).
Local Notation K := (@metric_closed_ball R T).
Local Notation mu W := (measure_restrict Leb W).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).
Variables (A : S_m H R^o 2) (c M : R).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).

Theorem menne_3_4_harmonic_half_ball_gradient_pointwise :
  exists C : R, 0 <= C /\
  forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (a : T) r j, 0 < r -> B a r `<=` U ->
    I (B a r) (fun x => NY (f x)) j ->
    forall x, K a (r/2) x ->
      NH (@current_map_differential R m k U f x) <= C*(r^+m.+1)^-1*j.
Proof.
have [C0 [hC0 hEstimate]] := @menne_3_4_harmonic_gradient_pointwise_from_lone R n k A c M hcM hM hStrong.
pose C := C0*(2:R)^+m.+1.
have hC : 0 <= C by rewrite /C mulr_ge0 // exprn_ge0 ?ler0n.
exists C; split; first exact hC.
move=> U f hHarm a r j hr hBU hI x hx.
pose s := r/2.
have hs : 0 < s := divr_gt0 hr (ltr0n R 2).
have hAdd : s+s=r.
  have e : (2:R)^-1+(2:R)^-1 = 1.
    apply: (mulfI (lt0r_neq0 (ltr0n R 2))).
    by rewrite mulrDr !mulfV ?pnatr_eq0 // mulr1.
  by rewrite /s -mulrDr e mulr1.
have hSub : B x s `<=` B a r.
  move=> y hy; apply: le_lt_trans (metric_triangle a x y) _.
  rewrite -hAdd.
  exact: ler_ltD hx hy.
have [j0 [hI0 /andP[hj0 hJ]]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb
  (B a r) (B x s) (fun y => NY (f y)) j hSub (@elliptic_open_ball_measurable R m x s)
  (fun y => inner_norm_nonnegative hY (f y)) hI.
have hCenter : K x (s/4) x by change (mdist x x <= s/4); rewrite mdistxx divr_ge0 ?ltW ?ler0n.
have hPt := @hEstimate U f hHarm x s j0 hs (subset_trans hSub hBU) hI0 x hCenter.
apply: le_trans hPt _.
have e : C0*(s^+m.+1)^-1=C*(r^+m.+1)^-1.
  rewrite /s /C exprMn exprVn invfM invrK; ring.
rewrite e.
have hInv : 0 <= (r^+m.+1)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have hK : 0 <= C/(r^+m.+1) := mulr_ge0 hC hInv.
exact (@ler_wpM2l R (C/(r^+m.+1)) hK j0 j hJ).
Qed.
End InteriorHarmonicHalfBall.
