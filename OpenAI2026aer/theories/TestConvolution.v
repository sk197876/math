(** OpenAI (2026), Lemma 2.4. Scalar convolution on tests,
    with differentiation in either factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts
  GradientDilation GradientTrace GradientSquare KernelDilation ExteriorKernel
  RegularisedWeak NewtonianDifferential NewtonianTrace NewtonianIntegral NewtonianWeak
  ConvolutionFubini ScalarConvolution WeightedCancellation.
From Federer Require Import LocallyIntegrableVectorFieldUP SmoothingConvolutionUP
  MeasureIntegralUniqueness.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialKernels
  ReflectedTest PotentialGradient PotentialIdentity PotentialWeakSum
  PotentialConvolution PotentialEntries PotentialWeak PotentialProfile PotentialOscillation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestConvolution.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Local Notation valL := (@aer_integral_value R m vol).
Local Notation conv := (is_smoothing_convolution hR).
Local Notation loc := (@is_locally_integrable_vector_field R V R^o N abs hN hR vol).
Variables (k f : V -> R) (r s : R).

(** Source for [aer_compact_local]: blueprint eq:lt:distribution-control.
    A continuous function with bounded support is locally integrable. *)
Lemma aer_compact_local : cont f -> cz_supported s f -> loc f.
Proof.
move=> cf off.
have [a fi] := cz_compact_integral cf off.
exact (cz_scalar_field fi).
Qed.

(** Source for [aer_convolve]: blueprint lt:potential.
    Use the Lebesgue integral for the value of the convolution. *)
Definition aer_convolve y := valL (fun x => k (y-x)*f x).

(** Source for [aer_convolve_graph]: blueprint eq:lt:distribution-control
    and Federer 4.1.2. Identify the convolution with the locally
    integrable field construction. *)
Lemma aer_convolve_graph :
  smooth k -> cz_supported r k -> loc f -> conv k f aer_convolve.
Proof.
move=> sk ok lf.
have [g cg] := cz_convolution_exists lf sk ok.
have eq : aer_convolve = g.
  by apply: funext=> y; exact (aer_integral_value_eq (cz_convolution_integral cg y)).
by rewrite eq.
Qed.

(** Source for [aer_convolve_test]: blueprint eq:lt:distribution-control.
    The support grows by at most the radius of the kernel. *)
Lemma aer_convolve_test :
  smooth k -> cz_supported r k -> cont f -> cz_supported s f ->
  smooth aer_convolve /\ cz_supported (r+s) aer_convolve.
Proof.
move=> sk ok cf ofr.
have lf := aer_compact_local cf ofr.
have cg := aer_convolve_graph sk ok lf.
exact (conj (cz_convolution_smooth lf sk ok cg) (cz_convolution_supported ok ofr cg)).
Qed.

End TestConvolution.

Section TestConvolutionPartial.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Local Notation valL := (@aer_integral_value R m vol).
Local Notation conv := (is_smoothing_convolution hR).
Local Notation loc := (@is_locally_integrable_vector_field R V R^o N abs hN hR vol).
Variables (k f : V -> R) (r s : R).
Local Notation C := (@aer_convolve R m).

(** Source for [aer_convolve_swap]: blueprint eq:lt:distribution-control.
    The reflection x to y minus x preserves the measure. *)
Lemma aer_convolve_swap :
  smooth k -> cz_supported r k -> loc f -> C k f = C f k.
Proof.
move=> sk ok lf.
apply: funext=> y; symmetry.
have gi := cz_convolution_integral (aer_convolve_graph sk ok lf) y.
have si := cz_reflected_integral gi y.
rewrite /aer_convolve; apply: aer_integral_value_eq.
have eq : (fun x => f (y-x)*k x) = (fun x => k (y-(y-x))*f (y-x)).
  by apply: funext=> x; rewrite subKr mulrC.
by rewrite eq.
Qed.

(** Source for [aer_convolve_partial]: blueprint eq:lt:distribution-control
    and Federer 4.1.2. Pass the partial derivative to the kernel. *)
Lemma aer_convolve_partial (l : V -> R) (i : 'I_m) :
  smooth k -> cz_supported r k -> smooth l -> cz_supported r l ->
  cz_partial i k l -> loc f -> cz_partial i (C k f) (C l f).
Proof.
move=> sk ok sl ol pk lf.
exact (cz_convolution_partial lf sk ok ol pk
  (aer_convolve_graph sk ok lf) (aer_convolve_graph sl ol lf)).
Qed.
End TestConvolutionPartial.
