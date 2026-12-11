(** Gilbarg and Trudinger (2001), section 7.3, pp. 149–150.
    A locally integrable field annihilating the test functions
    vanishes at its Lebesgue points. The translated kernels used
    in (7.17) are the tests in this argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP
  Distributions PartialFunctionBasic MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP MeasureIntegralUniqueness RealSubsetIntegralGraph
  LocallyIntegrableVectorFieldUP MeasureLebesgueSet CenteredBallRelations
  SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationNonzeroRadius
  SmoothingConvolutionUP SmoothingLebesguePoint ScalarVectorIntegralIdentification.
From GT2001 Require Import Mollification.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityPoints.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX _ GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX _ GX GS U hU).

Variables (f : X -> R^o) (g : R -> X -> R^o).
Hypothesis hField : @is_locally_integrable_vector_field R X R^o NX _ GX GS Leb f.
Hypothesis hConv : forall h, 0 < h -> is_smoothing_convolution GS (psi h) f (g h).
Hypothesis hZero : forall theta : DT,
  is_measure_subset_integral Leb (U : set T)
    (real_total_integrand (fun y : T => f y*tv theta y)) 0%:E.

Lemma gt_7_3_zero_action_at_lebesgue_point (x : XT) :
  U x ->
  @measure_lebesgue_set R [the metricType R of XT] [the metricType R of ST]
    Leb (@centered_closed_ball_relation R [the metricType R of XT])
    (partial_function_total (f : X -> ST)) x ->
  f x = 0.
Proof.
move=> hx hPoint.
have [r [hr hInside]] := @hU x hx.
have hRadius h : 0 < h -> h < r -> g h x = 0.
  move=> hh hhr.
  have hBall y : NX (y-x) <= h -> U y.
    move=> hy; have hy' := le_lt_trans hy hhr.
    have hi := hInside (y-x) hy'.
    by rewrite addrCA subrr addr0 in hi.
  have [theta hTheta] := @gt_7_3_interior_kernel_test R n U hU h x hh hBall.
  pose P y := psi h (x-y)*f y.
  have hOn y : U y -> P y = f y*tv theta y.
    by move=> hy; rewrite /P hTheta // mulrC.
  have hOff y : ~ U y -> P y = 0.
    move=> hy; have hOutside : h < NX (x-y).
      rewrite ltNge -opprB (real_seminorm_negate GX.1).
      by apply/negP=> hNear; exact: hy (hBall y hNear).
    have hK := @smoothing_dilation_zero_beyond_radius R n phi psi
      (@SmoothingKernel.laws R n) (@SmoothingDilation.laws R n phi) h hh (x-y) hOutside.
    by rewrite /P hK mul0r.
  have hI := (@real_subset_integral_total R T Leb U _ P 0%:E hOn hOff).1 (hZero theta).
  have hC := @scalar_vector_integral_identification R T Leb P (g h x) (@hConv h hh x).
  exact: EFin_inj (measure_integral_unique hC hI).
have hApprox := @smoothing_at_centered_lebesgue_point R n R^o _ GS
  (@scalar_norm_separable R) phi (@SmoothingKernel.laws R n) psi
  (@SmoothingDilation.laws R n phi) f hField g hConv x hPoint.
case: (eqVneq (f x) 0)=> // hNonzero.
have hPos : 0 < `|f x| by rewrite normr_gt0.
have [d [hd hD]] := @hApprox (`|f x|) hPos.
pose t := Order.min r d / 2.
have hd0 : 0 < Order.min r d by rewrite lt_min hr hd.
have ht : 0 < t by rewrite /t divr_gt0 ?ltr0n.
have hHalf : t < Order.min r d.
  rewrite /t ltr_pdivrMr ?ltr0n //.
  lra.
have hR : Order.min r d <= r by rewrite ge_min lexx.
have hLeD : Order.min r d <= d by rewrite ge_min lexx orbT.
have hTr := lt_le_trans hHalf hR.
have hTd := lt_le_trans hHalf hLeD.
have h := @hD t ht hTd.
by rewrite (@hRadius t ht hTr) sub0r normrN ltxx in h.
Qed.
End DensityPoints.
