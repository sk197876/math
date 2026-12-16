(** OpenAI (2026), Lemma 2.4. Pair the oscillation estimate
    with the test at the fixed scale. *)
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
  TestLimit TestFubini.
From Federer Require Import CompactNearbyUniformContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestConstant.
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
Local Notation Q := (omega * (2:R)^+m).
Variables (w : 'I_m -> V -> R) (C : R).
Hypothesis centre : aer_bounded_test eta w 1 C.

(** Source for [aer_test_integral]: blueprint eq:lt:distribution-control.
    Specify the Lebesgue integral of the test. *)
Lemma aer_test_integral : int f (valL f).
Proof.
have [b bi] := cz_compact_integral (norm_class_continuous (aer_test_smooth test 0%N))
  (aer_test_supported test).
by rewrite (aer_integral_value_eq bi).
Qed.

(** Source for [aer_distribution_oscillation]: blueprint lt:potential.
    Use Fubini for the fixed kernel. On the ball of radius two
    use the uniform oscillation estimate. Elsewhere the test
    vanishes. *)
Theorem aer_distribution_oscillation (eps : R) :
  aer_gradient_equation v F g -> aer_gradient_cost F g <= eps -> s < 2 ->
  `|act v (T eta f) - conv v eta 0 * valL f| <= (2*C*eps*M)*Q.
Proof.
move=> eq small s2.
pose k := conv v eta 0.
have ai := aer_signed_adjoint (cz_smooth_trace nf) (cz_trace_supported nf)
  (cz_trace_nonnegative nf) (norm_class_continuous (aer_test_smooth test 0%N))
  (aer_test_supported test) v.
have ci := @real_total_integral_scale R X vol mv _ _ k aer_test_integral.
have meas2 := borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m)
  (closed_borel_set (@metric_closed_ball_closed R X 0 2)).
have mi := cz_constant_integral mv (2*C*eps*M) meas2
  (euclidean_closed_ball_normalized_volume 0 (ler0n R 2)).
apply: (cz_integral_bound mv (real_total_integral_subtract mv ai ci) mi)=> x.
rewrite -mulrBl normrM.
have en := le_trans (aer_gradient_cost_nonnegative F g) small.
have nn := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2)
  (aer_test_constant centre)) en) (aer_test_constant test).
case: (ltP (N x) 2)=> inside.
- have bx : B 0 2 x by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0 ltW.
  rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) bx) mulr1.
  exact (ler_pM (normr_ge0 _) (normr_ge0 _) (aer_unit_oscillation centre eq small inside)
    (aer_test_bound test x)).
rewrite (aer_test_supported test (lt_le_trans s2 inside)) normr0 mulr0.
case: (pselect (B 0 2 x))=> bx.
- by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) bx) mulr1.
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) bx) mulr0.
Qed.

(** Source for [aer_distribution_control]: blueprint eq:lt:distribution-control.
    Divide by the trace mass. The centre is the one used in
    the weak estimate for the density. *)
Theorem aer_distribution_control (eps : R) :
  aer_gradient_equation v F g -> aer_gradient_cost F g <= eps -> s < 2 ->
  `|act v f - conv v eta 0 / a * valL f| <= ((L + 2*C*Q) / a) * eps * M.
Proof.
move=> eq small s2.
have one := aer_distribution_unit kernel test eq small s2.
have two := aer_distribution_oscillation eq small s2.
have ap := cz_trace_mass nf.
rewrite -(ler_pM2l ap) -{1}(ger0_norm (ltW ap)) -normrM.
rewrite mulrBr [a * (_ / a * _)]mulrA [a * (_ / a)]mulrC divfK ?(gt_eqF ap) //.
have tri := ler_normD (a*act v f - act v (T eta f))
  (act v (T eta f) - conv v eta 0 * valL f).
rewrite addrA subrK (distrC (a*act v f) (act v (T eta f))) in tri.
apply: (le_trans (le_trans tri (lerD one two))).
rewrite (mulrA a _ M) (mulrA a _ eps) (mulrA a _ a^-1) [a * (_ + _)]mulrC mulfK ?(gt_eqF ap) //.
by rewrite (_ : M*L*eps + 2*C*eps*M*Q = (L+2*C*Q)*eps*M) //; ring.
Qed.

End TestConstant.
