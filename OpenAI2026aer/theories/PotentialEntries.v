(** OpenAI (2026), Lemma 2.4. The estimates for the convolution
    with one signed measure, separately for both kinds of kernels. *)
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
  ConvolutionFubini.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialKernels
  ReflectedTest PotentialGradient PotentialIdentity PotentialWeakSum
  PotentialConvolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialEntries.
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
Variables (v : signed) (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed).
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R) (eta : V -> R)
  (a Z : R).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation K h i j := (cz_kernel_difference_at (A i j) h).
Local Notation rho h := (cz_kernel_dilate h eta).
Hypothesis kernel : aer_potential_kernel G A eta a Z.
Local Notation nf := (aer_potential_field kernel).
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation weak := (@aer_weak_estimate R m).
Variables (h : R) (hp : 0 < h) (h1 : h <= 1).

(** Source for [aer_weak_signed]: blueprint eq:lt:new-potential-bounds.
    Apply the positive measure estimate to both parts at level t/2. *)
Lemma aer_weak_signed (k : V -> R) (D : R) :
  (forall P : meas, weak (fun x => valm P (fun y => k (x-y))) (D * mass P)) ->
  weak (fun x => conv v k x) (2 * D * sizev v).
Proof.
move=> both; rewrite /aer_signed_mass -mulrA mulrDr.
exact (aer_weak_pair (u := (fun x => conv v k x)) (both v.1) (both v.2)
  (fun x _ => ler_normB _ _)).
Qed.

(** Source for [aer_hessian_entry]: blueprint eq:lt:new-potential-bounds.
    Apply the uniform weak estimate to one entry of the matrix. *)
Lemma aer_hessian_entry (i j : 'I_m) :
  weak (fun x => conv v (K h i j) x) (2 * Z * sizev v).
Proof.
apply: aer_weak_signed=> P t tp.
have mass_eq : (mu P setT <= (mass P)%:E)%E by rewrite (aer_mass_value P).
have [sk ok] := aer_hessian_test kernel hp h1 i j.
exact (@aer_hessian_weak R m G A eta a Z kernel i j (mu P) (fun x => valm P (fun y => K h i j (x-y))) h t (mass P)
  (aer_measure_law P) (aer_measure_regular P) mass_eq
  tp hp h1 (fun x _ => aer_translate_summable x sk ok P)).
Qed.

(** Source for [aer_primitive_entry]: blueprint eq:lt:new-potential-bounds.
    Apply Fubini's theorem and Chebyshev's inequality to the
    first derivative kernel. *)
Lemma aer_primitive_entry (j : 'I_m) :
  weak (fun x => conv v (W h j) x) (2 * L * sizev v).
Proof.
apply: aer_weak_signed=> P t tp.
have [sw ow _] := cz_field_difference nf hp h1 j.
have [b [bi bd]] := aer_primitive_mass kernel j hp h1.
exact (aer_convolution_weak P sw ow bi bd tp).
Qed.

End PotentialEntries.
