(** OpenAI (2026), Lemma 2.4. The adjoint of convolution
    on a compactly supported test. *)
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
  PotentialConvolution PotentialEntries PotentialWeak PotentialProfile PotentialOscillation TestConvolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestAdjoint.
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

(** Source for [aer_flip_supported]: blueprint eq:lt:distribution-control.
    Reflection across the origin preserves a centred ball. *)
Lemma aer_flip_supported :
  cz_supported r k -> cz_supported r (flip k).
Proof. by move=> ok x far; apply: ok; rewrite sub0r inner_normN. Qed.

(** Source for [aer_adjoint]: blueprint eq:lt:distribution-control.
    Reflect the kernel in the origin before convolving. *)
Definition aer_adjoint := C (flip k) f.

Hypotheses (sk : smooth k) (ok : cz_supported r k)
  (cf : cont f) (ofr : cz_supported s f).

(** Source for [aer_adjoint_integral]: blueprint eq:lt:distribution-control.
    The kernel is evaluated at x minus y, where x is the
    integration variable. *)
Lemma aer_adjoint_integral y :
  int (fun x => k (x-y)*f x) (aer_adjoint y).
Proof.
have cg := aer_convolve_graph (aer_reflection_smooth 0 sk)
  (aer_flip_supported ok) (aer_compact_local cf ofr).
have eq : (fun x => k (x-y)*f x) = (fun x => k (0-(y-x))*f x).
  by apply: funext=> x; rewrite sub0r opprB.
by rewrite eq; exact (cz_convolution_integral cg y).
Qed.

(** Source for [aer_adjoint_test]: blueprint eq:lt:distribution-control.
    Compact support and smoothness hold even for a continuous input. *)
Lemma aer_adjoint_test : smooth aer_adjoint /\ cz_supported (r+s) aer_adjoint.
Proof.
exact (aer_convolve_test (aer_reflection_smooth 0 sk) (aer_flip_supported ok) cf ofr).
Qed.

(** Source for [aer_adjoint_summable]: blueprint eq:lt:distribution-control.
    The adjoint can be paired with either positive part of any
    of the signed measures in the equation. *)
Lemma aer_adjoint_summable (P : aer_finite_measure R m) :
  integral (aer_measure_value P) aer_adjoint
    (aer_integral_value (aer_measure_value P) aer_adjoint).
Proof.
have [sf off] := aer_adjoint_test.
exact (aer_measure_test P (norm_class_continuous (sf 0%N)) off).
Qed.

(** Source for [aer_adjoint_bound]: blueprint eq:lt:new-potential-bounds.
    An absolute integral bound for the kernel gives a uniform
    estimate independent of the radius of the test. *)
Lemma aer_adjoint_bound (b M : R) :
  int (fun z => `|k z|) b -> (forall z, `|f z| <= M) ->
  forall y, `|aer_adjoint y| <= M * b.
Proof.
move=> ki fb y.
have ti := @real_translation_integral R V vol mv (-y) (fun z => `|k z|) b
  (@euclidean_distribution_measure_translation R m (-y)) ki.
have mi := @real_total_integral_scale R X vol mv _ _ M ti.
apply: (cz_integral_bound mv (aer_adjoint_integral y) mi)=> x.
by rewrite normrM mulrC; exact (ler_wpM2r (normr_ge0 _) (fb x)).
Qed.
End TestAdjoint.
