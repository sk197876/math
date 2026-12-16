(** OpenAI (2026), Lemma 2.4. Pass a derivative from the
    compact primitive to the test. *)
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
  MeasureIntegralUniqueness RealTranslationIntegral.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialKernels
  ReflectedTest PotentialGradient PotentialIdentity PotentialWeakSum
  PotentialConvolution PotentialEntries PotentialWeak PotentialProfile PotentialOscillation TestConvolution TestAdjoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestTransfer.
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
Local Notation flip f := (fun x : V => f (0-x)).
Local Notation T := (@aer_adjoint R m).
Variables (i : 'I_m) (l u : V -> R).
Hypotheses (sk : smooth k) (ok : cz_supported r k)
  (sf : smooth f) (ofr : cz_supported s f).

(** Source for [aer_adjoint_partial]: blueprint eq:lt:new-potential-bounds.
    Differentiate in the test after interchanging the factors
    of the convolution. *)
Lemma aer_adjoint_partial :
  smooth u -> cz_supported s u -> cz_partial i f u ->
  cz_partial i (T k f) (T k u).
Proof.
move=> su ou pu.
have sh := aer_reflection_smooth 0 sk.
have oh := aer_flip_supported ok.
have lh := aer_compact_local (norm_class_continuous (sh 0%N)) oh.
rewrite /aer_adjoint -(aer_convolve_swap sf ofr lh) -(aer_convolve_swap su ou lh).
exact (aer_convolve_partial sf ofr su ou pu lh).
Qed.

(** Source for [aer_adjoint_kernel_partial]: blueprint
    eq:lt:new-potential-bounds. The derivative of the reflected
    kernel has the opposite sign. *)
Lemma aer_adjoint_kernel_partial :
  smooth l -> cz_supported r l -> cz_partial i k l ->
  cz_partial i (T k f) (fun y => -T l f y).
Proof.
move=> sl ol pl.
have sh := aer_reflection_smooth 0 sk.
have oh := aer_flip_supported ok.
have [v [sv ov pv]] := cz_partial_exists i sh oh.
have pf := aer_reflection_partial 0 sk pl.
have ve z : v z = -l (0-z) := norm_partial_derivative_unique hR (pv z) (pf z).
have lf := aer_compact_local (norm_class_continuous (sf 0%N)) ofr.
have eq : C v f = (fun y => -T l f y).
  apply: funext=> y.
  have gi := cz_convolution_integral (aer_convolve_graph (aer_reflection_smooth 0 sl)
    (aer_flip_supported ol) lf) y.
  have ni := @real_total_integral_scale R X vol mv _ _ (-1) gi.
  rewrite mulN1r in ni.
  have ev : (fun x => v (y-x)*f x) = (fun x => -1 * (l (0-(y-x))*f x)).
    by apply: funext=> x; rewrite ve; ring.
  by rewrite /aer_convolve ev; exact (aer_integral_value_eq ni).
rewrite -eq.
exact (aer_convolve_partial sh oh sv ov pv lf).
Qed.

(** Source for [aer_adjoint_transfer]: blueprint eq:lt:new-potential-bounds.
    Identify both partial derivatives by uniqueness. *)
Theorem aer_adjoint_transfer :
  smooth l -> cz_supported r l -> cz_partial i k l ->
  smooth u -> cz_supported s u -> cz_partial i f u ->
  forall y, T k u y = -T l f y.
Proof.
move=> sl ol pl su ou pu y.
exact (norm_partial_derivative_unique hR (aer_adjoint_partial su ou pu y)
  (aer_adjoint_kernel_partial sl ol pl y)).
Qed.
End TestTransfer.
