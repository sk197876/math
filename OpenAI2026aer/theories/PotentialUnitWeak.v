(** OpenAI (2026), Lemma 2.4. One comparison constant for all
    regularisations on the observation ball. *)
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
  PotentialConvolution PotentialEntries PotentialWeak PotentialProfile PotentialOscillation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialUnitWeak.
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

(** Source for [aer_bounded_weak]: blueprint eq:lt:weak-one.
    At levels below a uniform bound use the volume of the
    entire ball. Above it the superlevel set is empty. *)
Lemma aer_bounded_weak (f : V -> R) (b : R) :
  0 <= b -> (forall x, N x < 2 -> `|f x| <= b) -> weak f (Q * b).
Proof.
move=> bn dom t tp.
pose E := [set x : X | N x < 2 /\ t < `|f x|].
have qn := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 m (ler0n R 2)).
case: (leP t b)=> high.
- have cov : E `<=` B 0 2.
    move=> x [near _]; by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0 ltW.
  apply: (le_trans (measure_mono mv cov)).
  rewrite (euclidean_closed_ball_normalized_volume _ (ler0n R 2)) lee_fin ler_pdivlMr //.
  exact (ler_wpM2l qn high).
have empty : E = set0.
  apply/seteqP; split=> x; last by [].
  move=> [near gt]; have := lt_le_trans gt (dom x near).
  by rewrite ltNge (ltW high).
change (is_true ((vol E <= (Q*b/t)%:E)%E)).
by rewrite empty (measure_empty mv) lee_fin; exact (divr_ge0 (mulr_ge0 qn bn) (ltW tp)).
Qed.

(** Source for [aer_smoothing_constant]: blueprint eq:lt:weak-one.
    The two terms come from the difference of the regularisations
    and the oscillation at unit scale. *)
Definition aer_smoothing_constant (C : R) := 2 * (m%:R * (2 * D) + Q * (2 * C)).

Variables (u : 'I_m -> V -> R) (C : R).
Hypothesis test : aer_bounded_test eta u 1 C.

(** Source for [aer_smoothed_weak]: blueprint eq:lt:weak-one.
    The centre value is independent of the regularisation radius. *)
Theorem aer_smoothed_weak (h eps : R) :
  (0 < m)%N -> aer_gradient_equation v F g -> aer_gradient_cost F g <= eps ->
  0 < h -> h <= 1 ->
  weak (fun x => conv v (rho h) x - conv v eta 0) (aer_smoothing_constant C * eps).
Proof.
move=> mp eq small hp h1.
have en := le_trans (aer_gradient_cost_nonnegative F g) small.
have bn := mulr_ge0 (mulr_ge0 (ler0n R 2) (aer_test_constant test)) en.
have fixed := @aer_bounded_weak (fun x => conv v eta x - conv v eta 0) _ bn
  (fun x near => aer_unit_oscillation test eq small near).
have moving := aer_potential_weak kernel hp h1 mp eq small.
have factor : aer_smoothing_constant C * eps =
    2 * (m%:R * (2 * D) * eps + Q * (2*C*eps)).
  by rewrite /aer_smoothing_constant; ring.
rewrite factor; apply: (aer_weak_pair moving fixed)=> x _.
have tri (p q r : R) : `|p-r| <= `|p-q|+`|q-r|.
  by move: (ler_normD (p-q) (q-r)); rewrite addrA subrK.
exact (tri _ _ _).
Qed.

End PotentialUnitWeak.
