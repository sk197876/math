(** OpenAI (2026), Lemma 2.4. The estimate on tests for the
    difference of the two regularisations. *)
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
  TestConvolution TestAdjoint TestTransfer TestTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestGradient.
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
Variables (f : V -> R) (u : 'I_m -> V -> R) (s M : R).
Hypothesis test : aer_bounded_test f u s M.

(** Source for [aer_test_summable]: blueprint eq:lt:distribution-control.
    Smoothness and bounded support suffice for the pairing. *)
Lemma aer_test_summable : summ f.
Proof.
move=> P; exact (aer_measure_test P (norm_class_continuous (aer_test_smooth test 0%N))
  (aer_test_supported test)).
Qed.

(** Source for [aer_test_partial_summable]: blueprint eq:lt:distribution-control.
    Apply the same argument to the partial derivatives. *)
Lemma aer_test_partial_summable i : summ (u i).
Proof.
move=> P; exact (aer_measure_test P (norm_class_continuous (aer_partial_smooth test i 0%N))
  (aer_partial_supported test i)).
Qed.

(** Source for [aer_distribution_column]: blueprint eq:lt:gradient-equation.
    Bound one component of the gradient against a smooth test. *)
Lemma aer_distribution_column j :
  aer_gradient_equation v F g -> s < 4 ->
  `|act v (u j)| <= M * (\sum_i sizev (F i j) + sizev (g j)).
Proof.
move=> eq s4.
rewrite (eq j f u s (aer_test_smooth test) s4 (aer_test_supported test)
  (aer_test_partial test)) mulrDr mulr_sumr.
apply: (le_trans (ler_normB _ _)); apply: lerD.
- apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
  exact (aer_act_bound _ (aer_test_partial_summable i) (aer_partial_bound test i)).
exact (aer_act_bound _ aer_test_summable (aer_test_bound test)).
Qed.
End TestGradient.

Section TestGradientEstimate.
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
Local Notation T := (@aer_adjoint R m).
Local Notation valL := (@aer_integral_value R m vol).
Variables (f : V -> R) (u : 'I_m -> V -> R) (s M : R).
Hypothesis test : aer_bounded_test f u s M.
Variables (h : R) (hp : 0 < h) (h1 : h <= 1).

(** Source for [aer_distribution_difference]: blueprint
    eq:lt:new-potential-bounds. Pair the divergence identity
    with v. For each column test the gradient equation with
    a component of the primitive convolved with f. *)
Theorem aer_distribution_difference (eps : R) :
  aer_gradient_equation v F g -> aer_gradient_cost F g <= eps -> s < 2 ->
  `|act v (T eta f) - act v (T (rho h) f)| <= M * L * eps.
Proof.
move=> eq small s2.
have [sr orh _ _] := cz_smoothing_density nf hp h1.
have cf := norm_class_continuous (aer_test_smooth test 0%N).
have ofr := aer_test_supported test.
have te := aer_adjoint_summable (cz_smooth_trace nf) (cz_trace_supported nf) cf ofr.
have tr := aer_adjoint_summable sr orh cf ofr.
have pt j := aer_primitive_test kernel test hp h1 j.
have si j := aer_test_partial_summable (pt j) j.
have trace : act v (T eta f) - act v (T (rho h) f) =
    \sum_j act v (T (W h j) (u j)).
  rewrite -(aer_act_subtract v te tr) -(@aer_act_sum R m v [the finType of 'I_m]
    (fun j => T (W h j) (u j)) si).
  congr (act v _); apply: funext=> y.
  exact (aer_test_divergence kernel test hp h1 y).
have ml : 0 <= M*L := mulr_ge0 (aer_test_constant test)
  (mulr_ge0 (ler0n R 2) (mulr_ge0 (ler0n R m) (ltW (euclidean_unit_ball_volumeE R m).2))).
have s4 : 1+s < 4.
  rewrite (_ : (4:R) = 1+3) ?ltrD2l; last by ring.
  by apply: (lt_trans s2); rewrite ltr_nat.
rewrite trace; apply: (le_trans _ (ler_wpM2l ml small)).
rewrite /aer_gradient_cost mulr_sumr.
apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> j _.
exact (aer_distribution_column (pt j) j eq s4).
Qed.
End TestGradientEstimate.
