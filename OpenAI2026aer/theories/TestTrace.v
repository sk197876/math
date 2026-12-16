(** OpenAI (2026), Lemma 2.4. The divergence identity for
    the primitive after convolution with a test. *)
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
  PotentialConvolution PotentialEntries PotentialWeak PotentialProfile PotentialOscillation TestConvolution TestAdjoint TestTransfer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestTrace.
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
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R) (eta : V -> R)
  (a Z : R).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation K h i j := (cz_kernel_difference_at (A i j) h).
Local Notation rho h := (cz_kernel_dilate h eta).
Hypothesis kernel : aer_potential_kernel G A eta a Z.
Local Notation nf := (aer_potential_field kernel).
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation T := (@aer_adjoint R m).
Local Notation valL := (@aer_integral_value R m vol).
Variables (f : V -> R) (u : 'I_m -> V -> R) (s M : R).
Hypothesis test : aer_bounded_test f u s M.
Variables (h : R) (hp : 0 < h) (h1 : h <= 1).

(** Source for [aer_adjoint_trace]: blueprint eq:lt:new-potential-bounds.
    Integrate the difference of the two regularisations
    against a common test. *)
Lemma aer_adjoint_trace y :
  T (rho h) f y - T eta f y = \sum_i T (K h i i) f y.
Proof.
have cf := norm_class_continuous (aer_test_smooth test 0%N).
have ofr := aer_test_supported test.
have [sr orh _ _] := cz_smoothing_density nf hp h1.
have gi := real_total_integral_subtract mv (aer_adjoint_integral sr orh cf ofr y)
  (aer_adjoint_integral (cz_smooth_trace nf) (cz_trace_supported nf) cf ofr y).
have sk i := aer_hessian_test kernel hp h1 i i.
have si := @cz_sum_integral R X vol mv [the finType of 'I_m]
  (fun i x => K h i i (x-y)*f x) (fun i => T (K h i i) f y)
  (fun i => aer_adjoint_integral (sk i).1 (sk i).2 cf ofr y).
have eq : (fun x => \sum_i K h i i (x-y)*f x) =
    (fun x => rho h (x-y)*f x - eta (x-y)*f x).
  by apply: funext=> x; rewrite -mulr_suml (cz_trace_difference nf) mulrBl.
rewrite eq in si.
by rewrite -(aer_integral_value_eq gi) (aer_integral_value_eq si).
Qed.

(** Source for [aer_test_divergence]: blueprint eq:lt:new-potential-bounds.
    Move the derivative in the trace to the test. This reverses
    the order of the two regularisations. *)
Lemma aer_test_divergence y :
  T eta f y - T (rho h) f y = \sum_j T (W h j) (u j) y.
Proof.
rewrite -opprB aer_adjoint_trace -sumrN.
apply: eq_bigr=> j _; symmetry.
have [sw ow pw] := cz_field_difference nf hp h1 j.
have [sk ok] := aer_hessian_test kernel hp h1 j j.
exact (aer_adjoint_transfer sw ow (aer_test_smooth test) (aer_test_supported test)
  sk ok (pw j) (aer_partial_smooth test j) (aer_partial_supported test j)
  (aer_test_partial test j) y).
Qed.

(** Source for [aer_primitive_test]: blueprint eq:lt:distribution-control.
    The primitive has bounded absolute integral independently
    of h. The test and its partials satisfy the same estimate. *)
Lemma aer_primitive_test j :
  aer_bounded_test (T (W h j) f) (fun i => T (W h j) (u i)) (1+s) (M*L).
Proof.
have [sw ow pw] := cz_field_difference nf hp h1 j.
have [b [bi bl]] := aer_primitive_mass kernel j hp h1.
have sf := aer_test_smooth test.
have ofr := aer_test_supported test.
have cf := norm_class_continuous (sf 0%N).
have su := aer_partial_smooth test.
have ou := aer_partial_supported test.
have cu i := norm_class_continuous (su i 0%N).
have [sg og] := aer_adjoint_test sw ow cf ofr.
have ti i := aer_adjoint_test sw ow (cu i) (ou i).
have mn := aer_test_constant test.
constructor.
- exact sg.
- exact og.
- exact (fun i => (ti i).1).
- exact (fun i => (ti i).2).
- move=> i; exact (aer_adjoint_partial sw ow sf ofr (su i) (ou i) (aer_test_partial test i)).
- exact (mulr_ge0 mn (mulr_ge0 (ler0n R 2) (mulr_ge0 (ler0n R m)
    (ltW (euclidean_unit_ball_volumeE R m).2)))).
- move=> y; exact (le_trans (aer_adjoint_bound sw ow cf ofr bi (aer_test_bound test) y)
    (ler_wpM2l mn bl)).
move=> i y.
exact (le_trans (aer_adjoint_bound sw ow (cu i) (ou i) bi (aer_partial_bound test i) y)
  (ler_wpM2l mn bl)).
Qed.

End TestTrace.
