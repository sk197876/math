(** Giusti (2003), Theorem 3.8, pp. 92–93. The common lens
    contains a ball of half the radius, and the time weight
    arising from Hölder and the dilation is integrable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerMetric InnerNorm InnerNormInequalities EuclideanBallVolume ClassOneWeakHarmonic CoveringFamilyUP
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP LebesgueScalarMeasure RealPower RealPowerRadialIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyGeometry.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ball := (@metric_open_ball R E).

Theorem giusti_3_8_ball_intersection_volume (x y : E) d :
  0 < d -> N (x-y) <= d ->
  (((euclidean_unit_ball_volume R m)*(d/2)^+m)%:E <= Leb (ball x d `&` ball y d))%E.
Proof.
move=> hd hXY.
pose c : E := x+(2:R)^-1*:(y-x).
have eCX : c-x=(2:R)^-1*:(y-x) by rewrite /c addrAC subrr add0r.
have eYC : y-c=(2:R)^-1*:(y-x).
  rewrite /c opprD addrA.
  have e : y-x-2^-1*:(y-x) = (1-2^-1)*:(y-x) by rewrite scalerBl scale1r.
  rewrite e.
  have hInv : ((2:R)^-1)*2 = 1 by rewrite mulVf ?pnatr_eq0.
  have hTwo : (2:R)^-1+2^-1 = 1 by move: hInv; rewrite mulr_natr mulr2n.
  have h : (1-(2:R)^-1)=(2:R)^-1 by rewrite -{1}hTwo addrK.
  by rewrite h.
have h2 : (0:R) <= 2^-1 by rewrite invr_ge0 ler0n.
have hCX : N (c-x) <= d/2.
  rewrite eCX inner_normZ (ger0_norm h2) mulrC.
  have h : N (y-x) <= d by rewrite -opprB inner_normN.
  exact: (@ler_wpM2r R _ h2 _ _ h).
have hCY : N (c-y) <= d/2.
  have h : c-y=-(y-c) by rewrite opprB.
  by rewrite h inner_normN eYC -eCX.
have hSub : ball c (d/2) `<=` ball x d `&` ball y d.
  move=> z hz; split.
  - change (is_true (mdist x z < d)); rewrite metric_sym inner_metric_distanceE.
    have hz0 : N (z-c) < d/2 by move: hz; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
    have e : z-x=(z-c)+(c-x) by rewrite addrA subrK.
    rewrite e; apply: le_lt_trans (inner_norm_triangle hX _ _) _.
    have h := ltr_leD hz0 hCX; lra.
  change (is_true (mdist y z < d)); rewrite metric_sym inner_metric_distanceE.
  have hz0 : N (z-c) < d/2 by move: hz; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  have e : z-y=(z-c)+(c-y) by rewrite addrA subrK.
  rewrite e; apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  have h := ltr_leD hz0 hCY; lra.
have hd2 : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
rewrite -(@elliptic_open_ball_measure R m c (d/2) hd2).
exact: (@measure_mono R E Leb (@euclidean_lebesgue_is_measure R m) _ _ hSub).
Qed.

Theorem giusti_3_8_morrey_time_weight p : m%:R < p ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) [set t : R | 0 < t <= 1]
    (real_total_integrand (fun t => real_power t (-m%:R/p))) ((1-m%:R/p)^-1)%:E.
Proof.
move=> hp.
have hp0 : 0 < p := le_lt_trans (ler0n R m) hp.
pose q := 1-m%:R/p.
have hq : 0 < q by rewrite /q subr_gt0 ltr_pdivrMr // mul1r.
have hI := @positive_radius_power_integral R q 1 hq (@ltr01 R).
rewrite real_power_one_base mulr1 in hI.
apply: (@real_subset_integral_total R R (@lebesgue_scalar_measure R) _
  (fun t => real_power t (-m%:R/p)) (positive_radius_power q 1) _ _ _).2.
- move=> t ht.
  have eq : q-1= -m%:R/p by rewrite /q; ring.
  by rewrite /positive_radius_power /= ht eq.
- move=> t ht.
  have h : (0 < t <= (1:R)) = false by apply/negbTE; apply/negP.
  by rewrite /positive_radius_power h.
exact hI.
Qed.
End SobolevMorreyGeometry.
