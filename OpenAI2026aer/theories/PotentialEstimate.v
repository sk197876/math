(** OpenAI (2026), Lemma 2.4. One constant and one centre for
    the weak estimate and the estimate on tests. *)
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
  PotentialConvolution PotentialEntries PotentialWeak PotentialProfile PotentialOscillation
  TestConvolution TestAdjoint TestTransfer TestTrace TestGradient TestApproximation
  TestLimit TestFubini TestConstant PotentialUnitWeak PotentialDensity
  RadialApproximation DensityWeak.
From Federer Require Import CompactNearbyUniformContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialEstimate.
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
Local Notation meas := (aer_finite_measure R m).
Local Notation mu := (@aer_measure_value R m).
Local Notation mass := (@aer_mass R m).
Local Notation valm P := (aer_integral_value (mu P)).
Local Notation summ := (fun f : V -> R => forall P : meas, integral (mu P) f (valm P f)).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).

Local Notation valL := (@aer_integral_value R m vol).
Local Notation weak := (@aer_weak_estimate R m).
Local Notation Q := (omega * (2:R)^+m).

(** Source for [aer_potential_estimate]: blueprint lt:potential,
    eq:lt:gradient-equation, eq:lt:weak-one and eq:lt:distribution-control.
    The two positive measures of a signed measure are its
    positive and negative parts when using the total variation
    bound. The estimate holds for every decomposition with the
    indicated sum of masses. *)
Definition aer_potential_estimate (D : R) :=
  forall (v : signed) (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed) (eps : R),
    aer_gradient_equation v F g -> aer_gradient_cost F g <= eps ->
    exists c : R,
      weak (fun x => aer_signed_density v x - c) (D * eps) /\
      forall (f : V -> R) (u : 'I_m -> V -> R) (s M : R),
        s < 2 -> aer_bounded_test f u s M ->
        `|act v f - c * valL f| <= D * eps * M.

Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R) (eta : V -> R)
  (a Z : R).
Hypothesis kernel : aer_potential_kernel G A eta a Z.
Local Notation nf := (aer_potential_field kernel).

(** Source for [aer_estimate_from_kernel]: blueprint lt:potential.
    Choose both constants before introducing any of the input
    measures. The centre is the normalised convolution at zero. *)
Theorem aer_estimate_from_kernel :
  (0 < m)%N -> aer_radial_profile eta ->
  exists D, 0 < D /\ aer_potential_estimate D.
Proof.
move=> mp radial.
have [w [C test]] := aer_bounded_test_exists (cz_smooth_trace nf) (cz_trace_supported nf).
pose U := aer_smoothing_constant m Z C / a.
pose H := (L+2*C*Q) / a.
pose D := Num.max 1 (Num.max U H).
have du : U <= D by rewrite /D le_max le_max lexx orbT.
have dh : H <= D by rewrite /D le_max le_max lexx !orbT.
exists D; split; first by rewrite /D lt_max ltr01.
move=> v F g eps eq small.
have en := le_trans (aer_gradient_cost_nonnegative F g) small.
exists (act v (fun y => eta (0-y)) / a); split.
- exact (aer_weak_increase (aer_density_weak kernel test radial mp eq small)
    (ler_wpM2r en du)).
move=> f u s M s2 phi.
exact (le_trans (aer_distribution_control kernel phi test eq small s2)
  (ler_wpM2r (aer_test_constant phi) (ler_wpM2r en dh))).
Qed.

End PotentialEstimate.
