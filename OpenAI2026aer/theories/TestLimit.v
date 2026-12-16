(** OpenAI (2026), Lemma 2.4. Remove the scale from the
    estimate on smooth tests. *)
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
  TestConvolution TestAdjoint TestTransfer TestTrace TestGradient TestApproximation.
From Federer Require Import CompactNearbyUniformContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestLimit.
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

(** Source for [aer_distribution_approximation]: blueprint lt:potential.
    Control the pairing error by the signed mass. The radius
    may depend on this mass. *)
Lemma aer_distribution_approximation (b : R) :
  0 < b -> exists h, [ /\ 0 < h, h <= 1 &
    `|act v (T (rho h) f) - a * act v f| <= b ].
Proof.
move=> bp.
have ap := cz_trace_mass nf.
have vn := aer_signed_mass_nonnegative v.
have vp : 0 < 1+sizev v by apply: lt_le_trans (_ : 1 <= _); rewrite ?ltr01 ?lerDl.
pose t := b / (a * (1+sizev v)).
have pos := mulr_gt0 ap vp.
have tp : 0 < t := divr_gt0 bp pos.
have cf := norm_class_continuous (aer_test_smooth test 0%N).
have ofr := aer_test_supported test.
have [d [dp near]] := aer_test_uniform cf ofr tp.
pose h := Num.min 1 (d/2).
have hp : 0 < h by rewrite /h lt_min ltr01 divr_gt0 // ltr0n.
have h1 : h <= 1 by rewrite /h ge_min lexx.
have hd : h < d.
  rewrite /h gt_min; apply/orP; right.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 d) ltr_pM2l // ltr1n.
exists h; split=> //.
have [sr orh nn ri] := cz_smoothing_density nf hp h1.
have tr := aer_adjoint_summable sr orh cf ofr.
have sf := aer_test_summable test.
have af : summ (fun x => a*f x).
  move=> P.
  have fi := @real_total_integral_scale R X _ (aer_measure_law P) _ _ a (sf P).
  by rewrite (aer_integral_value_eq fi).
rewrite -(aer_act_scale v a sf) -(aer_act_subtract v tr af).
apply: (le_trans (aer_act_bound v _ (aer_adjoint_approximation cf ofr sr orh nn ri near hd))).
- move=> P; have di := real_total_integral_subtract (aer_measure_law P) (tr P) (af P).
  by rewrite (aer_integral_value_eq di).
rewrite -mulrA /t.
apply: (le_trans (y := b/(a*(1+sizev v))*(a*(1+sizev v)))).
- by rewrite ler_pM2l // ler_pM2l // lerDr ler01.
by rewrite divfK ?(gt_eqF pos).
Qed.

(** Source for [aer_distribution_unit]: blueprint eq:lt:distribution-control.
    The bound for the difference does not depend on the scale.
    Pass to the limit before estimating the fixed regularisation. *)
Theorem aer_distribution_unit (eps : R) :
  aer_gradient_equation v F g -> aer_gradient_cost F g <= eps -> s < 2 ->
  `|act v (T eta f) - a * act v f| <= M * L * eps.
Proof.
move=> eq small s2.
apply/ler_addgt0Pr=> b bp.
have [h [hp h1 rem]] := aer_distribution_approximation bp.
have est := aer_distribution_difference kernel test hp h1 eq small s2.
have tri := ler_normD (act v (T eta f) - act v (T (rho h) f))
  (act v (T (rho h) f) - a*act v f).
by rewrite addrA subrK in tri; exact (le_trans tri (lerD est rem)).
Qed.
End TestLimit.
