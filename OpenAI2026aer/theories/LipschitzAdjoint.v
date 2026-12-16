(** OpenAI (2026), Lemma 2.5. Multiplication by the volume
    factor may leave a test of finite differentiability. *)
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
  TestConvolution TestAdjoint TestTransfer TestTrace TestGradient.
From Federer Require Import CompactNearbyUniformContinuity
  NormDifferentialLipschitzBound EuclideanCoordinateMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzAdjoint.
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
Variables (M a : R).
Hypotheses (sk : smooth k) (ok : cz_supported r k) (kn : forall z, 0 <= k z)
  (ki : int k a) (cf : cont f) (ofr : cz_supported s f)
  (lip : forall x y, `|f x-f y| <= M*N (x-y)).

(** Source for [aer_adjoint_translated]: blueprint lt:scalar.
    A change of variable places the parameter in the test. *)
Lemma aer_adjoint_translated y :
  int (fun z => f (y-z)*k (0-z)) (T k f y).
Proof.
have ai := aer_adjoint_integral sk ok cf ofr y.
have ti := cz_reflected_integral ai y.
have eq : (fun z => f (y-z)*k (0-z)) = (fun z => k (y-z-y)*f (y-z)).
  by apply: funext=> z; rewrite addrC addrK sub0r mulrC.
by rewrite eq.
Qed.

(** Source for [aer_adjoint_lipschitz]: blueprint lt:scalar.
    The Lipschitz bound is multiplied by the integral of the
    kernel. It is independent of the scale. *)
Lemma aer_adjoint_lipschitz x y :
  `|T k f x - T k f y| <= M*a*N (x-y).
Proof.
have di := real_total_integral_subtract mv (aer_adjoint_translated x) (aer_adjoint_translated y).
have ci := @real_total_integral_scale R X vol mv _ _ (M*N (x-y)) (cz_reflected_integral ki 0).
rewrite mulrAC; apply: (cz_integral_bound mv di ci)=> z.
rewrite -mulrBl normrM (ger0_norm (kn _)).
have le := lip (x-z) (y-z).
by rewrite opprB [x-z+_]addrA subrK in le; exact (ler_wpM2r (kn _) le).
Qed.

(** Source for [aer_adjoint_bounded_test]: blueprint eq:lt:distribution-control.
    Bound each partial derivative by evaluating the differential
    on a unit vector. *)
Theorem aer_adjoint_bounded_test :
  (forall z, `|f z| <= M) ->
  exists u, aer_bounded_test (T k f) u (r+s) (M*a).
Proof.
move=> fb.
have [sf off] := aer_adjoint_test sk ok cf ofr.
have [u [b test]] := aer_bounded_test_exists sf off.
have [D df] := cz_smooth_derivative sf.
have ika : int (fun z => `|k z|) a.
  by rewrite (_ : (fun z => `|k z|) = k) //; apply: funext=> z; rewrite ger0_norm.
have bd := aer_adjoint_bound sk ok cf ofr ika fb.
exists u; constructor.
- exact sf.
- exact off.
- exact (aer_partial_smooth test).
- exact (aer_partial_supported test).
- exact (aer_test_partial test).
- exact (le_trans (normr_ge0 _) (bd 0)).
- exact bd.
move=> i y.
have val := cz_partial_value df (aer_test_partial test i).
have du := norm_differential_global_lipschitz_bound hN hR (df y) aer_adjoint_lipschitz (e i).
by rewrite -val; move: du; rewrite euclidean_coordinate_unit_norm mulr1.
Qed.
End LipschitzAdjoint.
