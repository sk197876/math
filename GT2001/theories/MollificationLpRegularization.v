(** Gilbarg and Trudinger (2001), §7.2, pp. 147–149, (7.13) and (7.15).
    The actual regularisation of a Lebesgue-space field is smooth
    and satisfies the finite-exponent contraction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanDistributionMeasureContext
  RealMetricBackground ScalarNormMetricCompleteness LocalUniquenessExample NormClassOneUP
  NormClassZeroTopology NormRegularity BorelFunctionBasic
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP
  ScalarVectorIntegralIdentification
  SmoothingKernelUP SmoothingDilationUP SmoothingDilationSmooth SmoothingDilationNonzeroRadius
  SmoothingDilationIntegral SmoothingConvolutionUP CompactScalarKernelBound
  CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import MollificationLocalSummability MollificationActualContraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Regularization.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation S := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable p : R.
Variables (phi : X -> R) (psi : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi) (hPsi : is_smoothing_dilation phi psi).
Local Notation L := (total_scalar_lp Leb p%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb p%:E).

Local Lemma scalar_class_zero_continuous (f : X -> R) :
  norm_class_zero NX NS setT f -> continuous (fun x : E => (f x : M)).
Proof.
move=> hf x.
exact (@continuous_comp E S M (fun x : E => (f x : S)) (fun v : S => (v : M)) x
  (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT f x hf Logic.I)
  (@scalar_norm_to_line_continuous R (f x))).
Qed.

Theorem gt_7_13_smooth_lp_regularisation (f : X -> R) (h : R) :
  1 < p -> 0 < h -> L f ->
  exists g : X -> R,
    is_smoothing_convolution GS (psi h) f g /\
    norm_class_all_orders GX GS setT g /\ L g /\ N g <= N f.
Proof.
move=> hp hh hf.
have hField := @gt_7_2_finite_lp_locally_integrable R n p f hp hf.
have hKernel := @smoothing_dilation_smooth R n phi hPhi psi hPsi h hh.
have hOff := @smoothing_dilation_zero_beyond_radius R n phi psi hPhi hPsi h hh.
have hC := @scalar_norm_metric_complete R.
have hSep := @scalar_norm_separable R.
have [g hg] := @compact_smooth_convolution_exists R n R^o NS GS hC hSep
  f hField (psi h) hKernel h hOff.
have hSmooth := @compact_smooth_convolution_smooth R n R^o NS GS hC hSep
  f hField (psi h) h g hKernel hOff hg.
have hClass := norm_class_continuous (hKernel 0%N).
have [C [hC0 hBound]] := @compact_scalar_kernel_bound_exists R n (psi h) h hClass hOff.
have hK0 := @smoothing_dilation_nonnegative R n phi hPhi psi hPsi h hh.
have hKB z : 0 <= psi h z <= C.
  apply/andP; split; first exact: hK0.
  exact: le_trans (ler_norm _) (hBound z).
have hMass := @smoothing_dilation_integral_one R n phi psi hPhi hPsi h hh.
have hGNC := @scalar_class_zero_continuous g (norm_class_continuous (hSmooth 0%N)).
have hGC : continuous (fun x : T => (g x : M)).
  move=> x.
  exact (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (@hGNC x)).
have hGInt x : is_measure_integral Leb (real_total_integrand
    (fun y : T => psi h (x-y)*f y)) (g x)%:E.
  exact: (@scalar_vector_integral_identification R T Leb _ _ (hg x)).
have [hGL hNorm] := @gt_7_15_euclidean_convolution_lp R n p C (psi h)
  f g hp (scalar_class_zero_continuous hClass) hKB hMass hf
  (continuous_borel_function hGC) hGInt.
by exists g.
Qed.
End Regularization.
