(** OpenAI (2026), Lemma 2.4. The difference of the
    regularisations at scales h and one. *)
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
  ReflectedTest PotentialGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialIdentity.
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
Variables (h : R) (hp : 0 < h) (h1 : h <= 1).

(** Source for [aer_hessian_test]: blueprint eq:lt:gradient-equation.
    Each derivative of the compact primitive is itself a smooth
    function supported in the unit ball. *)
Lemma aer_hessian_test i j : smooth (K h i j) /\ cz_supported 1 (K h i j).
Proof.
have sk := cz_matrix_smooth nf i j.
split.
- by move=> n; exact (norm_class_subtract
    (cz_smooth_dilate h^-1 (h^+m)^-1 sk n) (sk n)).
exact (cz_difference_supported (cz_matrix_exterior nf i j) hp h1).
Qed.

(** Source for [aer_trace_pairing]: blueprint lt:potential.
    The trace of the matrix of kernels paired with v is the
    difference of the two regularisations of v. *)
Lemma aer_trace_pairing (x : V) :
  conv v (rho h) x - conv v eta x = \sum_i conv v (K h i i) x.
Proof.
have [sr orh _ _] := cz_smoothing_density nf hp h1.
have si i := aer_translate_summable x (aer_hessian_test i i).1 (aer_hessian_test i i).2.
rewrite -(aer_act_subtract v (aer_translate_summable x sr orh)
  (aer_translate_summable x (cz_smooth_trace nf) (cz_trace_supported nf))).
rewrite -(@aer_act_sum R m v [the finType of 'I_m] (fun i y => K h i i (x-y)) si).
by congr (act v _); apply: funext=> y; rewrite (cz_trace_difference nf).
Qed.

(** Source for [aer_potential_identity]: blueprint lt:potential,
    eq:lt:gradient-equation and eq:lt:new-potential-bounds.
    Apply the distribution equation to each component of the
    reflected field. Sum over the columns. *)
Theorem aer_potential_identity (x : V) :
  aer_gradient_equation v F g -> N x < 2 ->
  conv v (rho h) x - conv v eta x =
    \sum_j (\sum_i conv (F i j) (K h i j) x + conv (g j) (W h j) x).
Proof.
move=> eq near; rewrite aer_trace_pairing; apply: eq_bigr=> j _.
have [sw ow pw] := cz_field_difference nf hp h1 j.
exact (aer_gradient_translate j eq near sw ow
  (fun i => (aer_hessian_test i j).1) (fun i => (aer_hessian_test i j).2) pw).
Qed.

End PotentialIdentity.
