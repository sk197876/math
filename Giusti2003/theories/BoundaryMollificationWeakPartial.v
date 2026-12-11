(** Giusti (2003), section 3.3, pp. 88–89. Where the smoothing
    kernel remains inside the source domain, its classical partial
    on the smoothed value is the weak partial smoothed separately. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP NormHigherDifferentialUP NormClassHigherUP
  EuclideanLebesgueDimensions Hom ContinuousMultilinearSealed NormHigherMultiPartialUP SymmetricMultiIndices
  CompactSmoothConvolutionSmoothness SmoothingKernelSealed SmoothingDilationSealed SmoothingConvolutionUP
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius ScalarNormMetricCompleteness LocallyIntegrableVectorFieldUP
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness RealSubsetIntegralGraph SummableRealFunctionUP
  ScalarVectorIntegralIdentification TotalScalarCutoff.
From GT2001 Require Import WeakDerivative LocalMollification Mollification ConvolutionMultiPartial.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMollificationWeakPartial.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation Z := (fun l => @ContinuousMultilinear.space R l X R^o NX NS GX GS).
Local Notation ev := (fun l => @ContinuousMultilinear.evaluation R l X R^o NX NS GX GS).
Local Notation ZN := (fun l => @ContinuousMultilinear.norm R l X R^o NX NS GX GS).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation cut f := (@total_scalar_cutoff R T U f).
Local Notation Conv h f g := (is_smoothing_convolution GS (psi h) (cut f) g).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Lemma giusti_3_6_mollify_cutoff_integral (u K : X -> R) x a :
  Int (fun y => K (x-y)*cut u y) a -> Sub (fun y => u y*K (x-y)) a.
Proof.
move=> hI.
apply: (@real_subset_integral_total R T Leb U (fun y => u y*K (x-y))
  (fun y => K (x-y)*cut u y) a%:E _ _).2 hI.
- by move=> y hy; rewrite total_scalar_cutoff_on // mulrC.
by move=> y hy; rewrite total_scalar_cutoff_off // mulr0.
Qed.

Theorem giusti_3_6_mollify_weak_partial h i (alpha : symmetric_indices m i) (u w g q : X -> R) x :
  0 < h -> @gt_7_3_interior_domain R m U h x ->
  has_weak_derivative hU alpha u w ->
  @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb (cut u) ->
  Conv h u g -> Conv h w q ->
  has_norm_multi_partial NX ev ZN setT g alpha x (q x).
Proof.
move=> hh [r [hr hInside]] hWeak hF hg hq.
have hk0 := @SmoothingKernel.laws R m.
have hkD := @SmoothingDilation.laws R m phi.
have hK := @smoothing_dilation_smooth R m phi hk0 psi hkD h hh.
have hOff := @smoothing_dilation_zero_beyond_radius R m phi psi hk0 hkD h hh.
have hComplete := @scalar_norm_metric_complete R.
have hSep := @scalar_norm_separable R.
have hSmooth := @compact_smooth_convolution_smooth R m R^o NS GS hComplete hSep
  (cut u) hF (psi h) h g hK hOff hg.
have [DJ [hDJ _]] := (hK i).2.
have [GJ [hGJ _]] := (hSmooth i).2.
pose dK y := ev i (norm_multi_partial_arguments R alpha) (DJ y).
pose dg y := ev i (norm_multi_partial_arguments R alpha) (GJ y).
have hDK y : has_norm_multi_partial NX ev ZN setT (psi h) alpha y (dK y).
  by exists (DJ y); split=> //; exact: hDJ y Logic.I.
have hDG y : has_norm_multi_partial NX ev ZN setT g alpha y (dg y).
  by exists (GJ y); split=> //; exact: hGJ y Logic.I.
have [_ hConvolve] := @gt_7_3_convolution_multi_partial R m R^o NS GS hComplete
  (cut u) hSep hF (psi h) hK h hOff g hg i alpha dK dg hDK hDG.
have hD := @giusti_3_6_mollify_cutoff_integral u dK x (dg x)
  (@scalar_vector_integral_identification R T Leb _ _ (hConvolve x)).
have hQ := @giusti_3_6_mollify_cutoff_integral w (psi h) x (q x)
  (@scalar_vector_integral_identification R T Leb _ _ (hq x)).
have [b [hB hW]] := @gt_7_3_weak_convolution_identity R m U hU h x i alpha u w DJ
  hh (fun y hy => @hInside y (le_trans hy (ltW hr))) hWeak (fun y => hDJ y Logic.I).
have eD := EFin_inj (measure_integral_unique hD hB).
have eQ := EFin_inj (measure_integral_unique hQ hW).
by rewrite eQ -eD; exact: hDG.
Qed.
End BoundaryMollificationWeakPartial.
