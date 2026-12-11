(** Gilbarg and Trudinger (2001), Lemma 7.3, p. 150, equation (7.17),
    with the compact truncation of LocalMollification.v taken along an
    arbitrary compact subset C of Omega instead of a closed ball. The
    regularisation of the truncation is smooth on R^n, and at every
    point x whose closed h-ball lies in C its value and its classical
    multiindex derivative are the integrals of (7.13) and (7.17). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormDifferentialUP EuclideanLebesgueDimensions
  RealMetricBackground ScalarNormMetricCompleteness LocalUniquenessExample
  LocallyIntegrableVectorFieldUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralUniqueness
  RealSubsetIntegralGraph SummableRealFunctionUP NormHigherMultiPartialUP
  SymmetricMultiIndices ContinuousMultilinearSealed
  CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  SmoothingConvolutionUP ScalarVectorIntegralIdentification
  SmoothingKernelSealed SmoothingDilationSealed SmoothingDilationSmooth
  SmoothingDilationNonzeroRadius.
From GT2001 Require Import WeakDerivative Mollification ConvolutionMultiPartial
  LocalMollification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactInteriorMollification.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Z :=
  (fun i => @ContinuousMultilinear.space R i X R^o NX NS GX GS).
Local Notation ev :=
  (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN :=
  (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Variable U : set NT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.

(** Source for [gt_7_3_compact_mollification]: Lemma 7.3, p. 150,
    equation (7.17), for the regularisation of u truncated to a compact
    subset C of Omega. The proof is that of
    [gt_7_3_local_mollification] with the closed ball replaced by C. *)
Theorem gt_7_3_compact_mollification (C : set NT) (h : R) i
    (alpha : symmetric_indices n i) (u w : X -> R) :
  0 < h -> compact C -> C `<=` U ->
  @has_weak_derivative R n U hU i alpha u w ->
  exists g q : X -> R,
    norm_class_all_orders GX GS setT g /\
    (forall y, has_norm_multi_partial NX ev ZN setT g alpha y (q y)) /\
    forall y, (forall z, NX (z-y) <= h -> C z) ->
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => u z * psi h (y-z))) (g y)%:E /\
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => w z * psi h (y-z))) (q y)%:E.
Proof.
move=> hh hC hCU hWeak.
pose F := gt_7_3_compact_truncation C u.
have [hu _ _] := hWeak.
have hField : @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb F.
  exact: (@gt_7_3_compact_truncation_integrable R n U C u hC hCU hu).
have hk0 := @SmoothingKernel.laws R n.
have hkD := @SmoothingDilation.laws R n phi.
have hK := @smoothing_dilation_smooth R n phi hk0 psi hkD h hh.
have hOff z : h < NX z -> psi h z = 0.
  exact: (@smoothing_dilation_zero_beyond_radius R n phi psi hk0 hkD h hh).
have hComplete := @scalar_norm_metric_complete R.
have hSep := @scalar_norm_separable R.
have [g hg] := @compact_smooth_convolution_exists R n R^o NS GS hComplete hSep
  F hField (psi h) hK h hOff.
have hSmooth := @compact_smooth_convolution_smooth R n R^o NS GS hComplete hSep
  F hField (psi h) h g hK hOff hg.
have [Kjet [hKjet _]] := (hK i).2.
have [Gjet [hGjet _]] := (hSmooth i).2.
pose theta y := ev i (norm_multi_partial_arguments R alpha) (Kjet y).
pose q y := ev i (norm_multi_partial_arguments R alpha) (Gjet y).
have hTheta y : has_norm_multi_partial NX ev ZN setT (psi h) alpha y (theta y).
  by exists (Kjet y); split=> //; exact: hKjet y Logic.I.
have hQ y : has_norm_multi_partial NX ev ZN setT g alpha y (q y).
  by exists (Gjet y); split=> //; exact: hGjet y Logic.I.
have [hThetaOff hConv] := @gt_7_3_convolution_multi_partial R n R^o NS GS
  hComplete F hSep hField (psi h) hK h hOff g hg i alpha theta q hTheta hQ.
exists g, q; split=> //; split=> // y hSupport.
have hLocal (Kf : X -> R) a :
    (forall z, h < NX z -> Kf z = 0) ->
    is_measure_integral Leb (real_total_integrand (fun z => Kf (y-z) * F z))
      a%:E ->
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun z => u z * Kf (y-z))) a%:E.
  move=> hZero hInt.
  apply: (@real_subset_integral_total R T Leb U (fun z => u z*Kf (y-z))
    (fun z => Kf (y-z)*F z) a%:E _ _).2 hInt.
  - move=> z hz; rewrite /F /gt_7_3_compact_truncation; case: pselect=> hzC.
      exact: mulrC.
    have hzR : h < NX (z-y).
      rewrite ltNge; apply/negP=> hzNear; exact: hzC (hSupport z hzNear).
    have hzR' : h < NX (y-z) by rewrite (real_seminorm_subtract GX.1 y z).
    by rewrite (hZero _ hzR') !mulr0.
  - move=> z hz; rewrite /F /gt_7_3_compact_truncation; case: pselect=> hzC.
      by exfalso; exact: hz (hCU z hzC).
    by rewrite mulr0.
have hgY := @hLocal (psi h) (g y) hOff
  (@scalar_vector_integral_identification R T Leb _ _ (hg y)).
have hqY := @hLocal theta (q y) hThetaOff
  (@scalar_vector_integral_identification R T Leb _ _ (hConv y)).
split; first exact hgY.
have hInsideY z hz := hCU z (hSupport z hz).
have [a [ha hb]] := @gt_7_3_weak_convolution_identity R n U hU h y i alpha u w
  Kjet hh hInsideY hWeak (fun z => hKjet z Logic.I).
have e : (q y : R) = a := EFin_inj (measure_integral_unique hqY ha).
by rewrite e.
Qed.
End CompactInteriorMollification.
