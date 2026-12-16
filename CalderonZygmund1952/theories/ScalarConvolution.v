(** Calderón–Zygmund (1952), Chapter I. Smooth convolutions
    of summable scalar functions, using Federer 4.1.2. *)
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
From Federer Require Import LocallyIntegrableVectorFieldUP
  GloballySummableFieldLocalIntegrability ScalarVectorIntegralIdentification
  ScalarNormMetricCompleteness LocalUniquenessExample SmoothingConvolutionUP
  SummableRealNormed CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  CompactSmoothConvolutionDirectional MeasureIntegralUniqueness.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarConvolution.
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
Local Notation conv := (is_smoothing_convolution hR).
Local Notation local_int := (@is_locally_integrable_vector_field R V R^o N abs hN hR vol).
Variables (f k g : V -> R) (a r s : R).

(** Source for [cz_scalar_field]: blueprint eq:weak:L2.
    A summable scalar function has locally integrable norm. *)
Lemma cz_scalar_field : int f a -> local_int f.
Proof.
move=> fi.
have sf : summable_real_functions vol f by exists a.
have [b ab] := summable_real_absolute mv sf.
exact (@globally_summable_field_locally_integrable R m R^o abs hR f b
  (real_integrand_measurable_scalar_norm mv fi.1) ab).
Qed.

(** Source for [cz_convolution_exists]: blueprint eq:weak:L2.
    Apply Federer 4.1.2 to the scalar Banach space. *)
Theorem cz_convolution_exists :
  local_int f -> smooth k -> cz_supported r k ->
  exists G, conv k f G.
Proof.
move=> lf sk off.
exact (@compact_smooth_convolution_exists R m R^o abs hR
  (@scalar_norm_metric_complete R) (@scalar_norm_separable R) f lf k sk r off).
Qed.

(** Source for [cz_convolution_smooth]: blueprint eq:weak:L2.
    Smoothness is needed for the two integrations by parts. *)
Theorem cz_convolution_smooth :
  local_int f -> smooth k -> cz_supported r k -> conv k f g -> smooth g.
Proof.
move=> lf sk off cg.
exact (@compact_smooth_convolution_smooth R m R^o abs hR
  (@scalar_norm_metric_complete R) (@scalar_norm_separable R) f lf k r g sk off cg).
Qed.

(** Source for [cz_convolution_integral]: blueprint eq:weak:L2.
    Evaluate the scalar convolution against the identity
    functional. *)
Lemma cz_convolution_integral : conv k f g ->
  forall x, int (fun y => k (x-y)*f y) (g x).
Proof.
move=> cg x.
exact (@scalar_vector_integral_identification R X vol (fun y => k (x-y)*f y) _ (cg x)).
Qed.

(** Source for [cz_convolution_supported]: blueprint eq:weak:support.
    A sum of support radii suffices. *)
Lemma cz_convolution_supported :
  cz_supported r k -> cz_supported s f -> conv k f g -> cz_supported (r+s) g.
Proof.
move=> ok ofr cg x far.
have gi := cz_convolution_integral cg x.
have zi := @real_total_integral_scale R X vol mv _ _ 0 gi.
have eq : (fun y => 0*(k (x-y)*f y)) = (fun y => k (x-y)*f y).
  apply: funext=> y; rewrite mul0r.
  case: (leP (N y) s)=> [near|high]; last by rewrite (ofr _ high) mulr0.
  have tri := inner_norm_triangle hB (x-y) y.
  rewrite subrK in tri.
  have outside : r < N (x-y) by move: tri near far; lra.
  by rewrite (ok _ outside) mul0r.
rewrite eq mul0r in zi.
by have e := measure_integral_unique gi zi; injection e.
Qed.

(** Source for [cz_convolution_partial]: blueprint eq:weak:L2.
    Differentiation passes to the compact kernel. *)
Lemma cz_convolution_partial (l u : V -> R) (i : 'I_m) :
  local_int f -> smooth k -> cz_supported r k -> cz_supported r l ->
  cz_partial i k l -> conv k f g -> conv l f u -> cz_partial i g u.
Proof.
move=> lf sk ok ol pk cg cu.
have [D dk] := cz_smooth_derivative sk.
have eq := cz_partial_value dk pk.
move=> x; exact (@compact_smooth_convolution_directional_derivative R m R^o abs hR
  f g u k l r lf sk ok ol cg cu (e i) D dk (fun z => congr1 (fun F => F z) eq) x).
Qed.
End ScalarConvolution.
