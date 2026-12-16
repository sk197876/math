(** OpenAI (2026), Lemma 2.4. Approximation on tests is
    uniform on the whole space. *)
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
From Federer Require Import CompactNearbyUniformContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestApproximation.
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
Local Notation ball r := [set x : V | N (x-0) <= r].
Local Notation cpt r := (@finite_norm_closed_ball_compact R V m e
  (@coordinate_basisP R m) N hN 0 r).
Variables (f : V -> R) (s : R).
Hypotheses (cf : cont f) (ofr : cz_supported s f).

(** Source for [aer_test_uniform]: blueprint lt:potential.
    If at least one of the values is nonzero, one of the points
    belongs to the compact ball of radius s. *)
Lemma aer_test_uniform (t : R) :
  0 < t -> exists d, 0 < d /\ forall x y, N (x-y) < d -> `|f x - f y| <= t.
Proof.
move=> tp.
have [d [dp near]] := @norm_class_zero_compact_uniform_nearby R V R^o N abs hN hR
  (fun _ => True) (ball s) f (cpt s) (fun _ _ => I) cf t tp.
exists d; split=> // x y small.
case: (leP (N y) s)=> hy.
- have bys : ball s y by rewrite /= subr0.
  exact (ltW (near y x bys I small)).
case: (leP (N x) s)=> hx.
- have bxs : ball s x by rewrite /= subr0.
  have close : N (y-x) < d by rewrite -(inner_normN hB) opprB.
  rewrite distrC; exact (ltW (near x y bxs I close)).
by rewrite (ofr hx) (ofr hy) subrr normr0 ltW.
Qed.

(** Source for [aer_adjoint_approximation]: blueprint lt:potential.
    Average the difference of the two test values with the
    nonnegative kernel supported in the small ball. *)
Lemma aer_adjoint_approximation (k : V -> R) (a t d h : R) :
  smooth k -> cz_supported h k -> (forall z, 0 <= k z) -> int k a ->
  (forall x y, N (x-y) < d -> `|f x - f y| <= t) -> h < d ->
  forall y, `|aer_adjoint k f y - a*f y| <= t*a.
Proof.
move=> sk ok kn ki near hd y.
have ti := @real_translation_integral R V vol mv (-y) k a
  (@euclidean_distribution_measure_translation R m (-y)) ki.
have mi := @real_total_integral_scale R X vol mv _ _ t ti.
have fi := @real_total_integral_scale R X vol mv _ _ (f y) ti.
have di := real_total_integral_subtract mv (aer_adjoint_integral sk ok cf ofr y) fi.
rewrite [a*_]mulrC; apply: (cz_integral_bound mv di mi)=> x.
rewrite [k _ * f x]mulrC -mulrBl normrM (ger0_norm (kn _)).
case: (leP (N (x-y)) h)=> bound.
- exact (ler_wpM2r (kn _) (near _ _ (le_lt_trans bound hd))).
by rewrite (ok _ bound) !mulr0.
Qed.
End TestApproximation.
