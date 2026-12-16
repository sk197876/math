(** OpenAI (2026), Lemma 2.4. The weak estimate for the density
    follows by differentiation and continuity from below. *)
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
  PotentialConvolution PotentialEntries PotentialWeak PotentialProfile PotentialOscillation
  PotentialUnitWeak PotentialDensity RadialApproximation SignedSmoothing SuperlevelLimit.
From Federer Require Import RegularMeasureContinuity ExtendedRealLimitBounds
  RegularMeasureUP MeasureAlmostUP MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityWeak.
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
Local Notation D := (m%:R * (2*Z) + 2*L).
Local Notation Q := (omega * (2:R)^+m).
Variables (u : 'I_m -> V -> R) (C : R).
Hypotheses (test : aer_bounded_test eta u 1 C) (radial : aer_radial_profile eta).

(** Source for [aer_strict_level]: blueprint eq:lt:weak-one.
    Keep the original strict threshold in the passage to the
    limit. The admissible error depends on the point. *)
Lemma aer_strict_level (p b k t : R) :
  `|p-b*a| < `|b*a-k| - t*a ->
  t*a < `|p-k|.
Proof.
move=> small.
have tri := ler_normD (b*a-p) (p-k).
rewrite addrA subrK (distrC (b*a) p) in tri.
by lra.
Qed.

(** Source for [aer_density_weak]: blueprint eq:lt:weak-one.
    Divide the centre and the weak bound by the same positive
    trace mass. The centre is independent of the scale. *)
Theorem aer_density_weak (eps : R) :
  (0 < m)%N -> aer_gradient_equation v F g -> aer_gradient_cost F g <= eps ->
  weak (fun x => aer_signed_density v x - conv v eta 0 / a)
    (aer_smoothing_constant m Z C / a * eps).
Proof.
move=> mp eq small t tp.
pose k := conv v eta 0.
pose U h := [set x : X | N x < 2 /\ t*a < `|conv v (rho h) x - k|].
have ap := cz_trace_mass nf.
have ae := aer_signed_smoothing_ae v kernel radial mp.
have reg := borel_regular_is_regular mv (euclidean_lebesgue_borel_regular R m).
apply: (@aer_superlevel_limit R X vol mv reg _ _ U _ ae).
- move=> h hp h1.
  have bd := aer_smoothed_weak kernel test mp eq small hp h1 (mulr_gt0 tp ap).
  rewrite (mulrAC _ a^-1 eps) -(mulrA _ a^-1 t^-1)
    -invrM ?unitfE ?(gt_eqF ap) ?(gt_eqF tp) //; exact bd.
move=> x [inside gt] lim.
have gap : 0 < `|aer_signed_density v x * a-k| - t*a.
  rewrite subr_gt0.
  have := ltr_pM2r ap t `|aer_signed_density v x-k/a|.
  rewrite -{3}(ger0_norm (ltW ap)) -normrM mulrBl divfK ?(gt_eqF ap) //.
  by move=> ->.
have [d [dp near]] := lim _ gap.
exists d; split=> // h hp hd; split=> //.
exact (aer_strict_level (near h hp hd)).
Qed.

End DensityWeak.
