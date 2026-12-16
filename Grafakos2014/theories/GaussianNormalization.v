(** Grafakos (2014), Appendix A.1, p. 563, and (2.2.12),
    p. 109. The Gaussian integral uses the same circular
    half-period as the Fourier phase. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import EulerGamma EulerGammaOne EulerGammaHalfParameters EulerGammaGaussian
  GammaHalfSequences GammaSquareIntegrand RealPower RealExponentialSealed
  EuclideanBallVolume UnitBallGammaVolume CircularUnitCircleLength CircularTrigonometrySealed
  LebesgueScalarMeasure RealMetricBackground ScalarAffinePushforward
  MeasureUP SummableRealArithmetic MeasureScaleIntegral MeasurePushforward PushforwardIntegral
  PushforwardMeasurabilityTransfer MeasureIntegralUP MeasureIntegralGraphEquivalence
  ExtendedRealOrderTopology PartialFunctionUP SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianNormalization.
Variable R : realType.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation M := (real_line_metric R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation Int f a := (is_measure_integral L (real_total_integrand f) a%:E).

Lemma grafakos_gaussian_half_period_positive : 0 < pi.
Proof.
rewrite -(@circular_half_period_planar_volume R).
exact: (euclidean_unit_ball_volumeE R 2).2.
Qed.

Lemma grafakos_gaussian_gamma_half : euler_gamma_half R = Num.sqrt pi.
Proof.
have hdim : (0 < 2)%N by [].
have hA := @euclidean_unit_ball_gamma_volume_product R 2 hdim.
have hHalf : (2:R)/2 = 1 by rewrite divff ?pnatr_eq0.
have hG := @euler_gamma_equal_parameters R ((2:R)/2) 1
  (@positive_dimension_half R 2 hdim) (@ltr01 R) hHalf.
rewrite (@euler_gamma_one R (@ltr01 R)) in hG.
rewrite (@circular_half_period_planar_volume R) hG in hA.
have eTwo : (2%:R:R) = 2 by [].
rewrite eTwo hHalf !mul1r divr1 in hA.
have hGamma0 : 0 <= euler_gamma_half R := ltW (euler_gamma_positive _).
have hPi0 := ltW grafakos_gaussian_half_period_positive.
apply/eqP; rewrite eq_le; apply/andP; split.
- by rewrite -(ler_sqr hGamma0 (sqrtr_ge0 pi)) sqr_sqrtr // -hA.
by rewrite -(ler_sqr (sqrtr_ge0 pi) hGamma0) sqr_sqrtr // -hA.
Qed.

Theorem grafakos_2_2_12_gaussian_integral :
  Int (fun t : R => exp (-t^+2)) (Num.sqrt pi).
Proof.
have h := @euler_gamma_gaussian_integral R (1/2) (@positive_real_half R).
change (Int (gamma_square_integrand (1/2)) (euler_gamma_half R)) in h.
have e : gamma_square_integrand (1/2:R) = fun t : R => exp (-t^+2).
  apply: funext=> t; rewrite /gamma_square_integrand.
  have e0 : (2:R)*(1/2)-1 = 0 by rewrite mul1r divff ?pnatr_eq0 // subrr.
  by rewrite e0 real_power_zero_exponent mulr1.
by rewrite e grafakos_gaussian_gamma_half in h.
Qed.

Lemma grafakos_scalar_dilation_integral (g : R -> R) (a r : R) :
  0 < r -> Int g a -> Int (fun t : R => g (r*t)) (r^-1*a).
Proof.
move=> hr hg.
pose F (t : M) := r*t+0.
have hF := @scalar_affine_pushforward_measure R r 0 (lt0r_neq0 hr).
rewrite (ger0_norm (ltW hr)) -/F in hF.
have hrI : 0 < r^-1 by rewrite invr_gt0.
have hG := @measure_scale_integral R R L hL (r^-1) hrI (real_total_integrand g)
  a%:E hg.
rewrite -hF -EFinM in hG.
have hInj : injective F.
  move=> x y; rewrite /F !addr0=> hxy.
  exact: (mulfI (lt0r_neq0 hr) hxy).
have hMeas := @measurable_function_pushforward_precompose R R R (extended_real_line R)
  F L (real_total_integrand g) hInj hG.1.
have hi := (@measure_pushforward_integral_iff R R R L hL F
  (real_total_integrand g) hMeas _).2 hG.
apply: (measure_integral_graph_equivalent _ hi)=> t z.
change (partial_function_graph (real_total_integrand g) (F t) z <->
    partial_function_graph (real_total_integrand (fun s : R => g (r*s))) t z).
by rewrite !real_total_integrand_graph /F addr0.
Qed.

Lemma grafakos_gaussian_scaled_integral (r : R) :
  0 < r -> Int (fun t : R => exp (-((r*t)^+2))) (r^-1*Num.sqrt pi).
Proof.
move=> hr.
exact: (@grafakos_scalar_dilation_integral _ _ r hr grafakos_2_2_12_gaussian_integral).
Qed.

Theorem grafakos_2_2_9_unit_gaussian_integral :
  Int (fun t : R => exp (-pi*t^+2)) 1.
Proof.
have hp := grafakos_gaussian_half_period_positive.
have hS : 0 < Num.sqrt pi by rewrite sqrtr_gt0.
have h := @grafakos_gaussian_scaled_integral (Num.sqrt pi) hS.
have e : (fun t : R => exp (-((Num.sqrt pi*t)^+2))) =
    fun t : R => exp (-pi*t^+2).
  apply: funext=> t; rewrite exprMn sqr_sqrtr ?ltW //.
  by rewrite mulNr.
by rewrite e mulVf ?gt_eqF in h.
Qed.
(** The finite first absolute moment supplies the derivative majorant
    on a bounded range of vertical shifts in Example 2.2.9. *)
Lemma grafakos_gaussian_first_moment :
  Int (fun t : R => `|t|*exp (-pi*t^+2)) pi^-1.
Proof.
have hg := @euler_gamma_gaussian_integral R 1 (@ltr01 R).
rewrite (@euler_gamma_one R (@ltr01 R)) in hg.
have eG : gamma_square_integrand (1:R) = fun t : R => `|t|*exp (-t^+2).
  apply: funext=> t; rewrite /gamma_square_integrand mulr1.
  have e : (2:R)-1 = 1 by ring.
  by rewrite e real_power_one_exponent ?normr_ge0 // mulrC.
rewrite eG in hg.
pose r := Num.sqrt pi.
have hp := grafakos_gaussian_half_period_positive.
have hr : 0 < r by rewrite /r sqrtr_gt0.
have he : r^+2 = pi by rewrite /r sqr_sqrtr ?ltW.
have hi := @grafakos_scalar_dilation_integral _ 1 r hr hg.
have hs := @real_total_integral_scale R R L hL _ _ r^-1 hi.
have eF : (fun t : R => r^-1*(`|r*t|*exp (-((r*t)^+2)))) =
    fun t : R => `|t|*exp (-pi*t^+2).
  apply: funext=> t; rewrite normrM (ger0_norm (ltW hr)) !mulrA mulVf ?gt_eqF // mul1r.
  rewrite exprMn he.
  congr (_*exp _); ring.
rewrite eF mulr1 -expr2 exprVn he in hs.
exact: hs.
Qed.
End GaussianNormalization.
