(** Calderón–Zygmund (1952), Chapter I. The weak estimate for
    the regularised Hessian applied to a finite measure. *)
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
From Federer Require Import NormRegularityFiniteSum.
From CalderonZygmund1952 Require Import CompactPartial PartialProducts
  KernelDilation ExteriorKernel RegularisedWeak GradientDilation GradientTrace
  FiniteMeasureWeak MatrixSquare GradientSquare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientWeak.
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
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R)
  (eta : V -> R) (a : R).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation K h i j := (cz_kernel_difference_at (A i j) h).
Local Notation rho h := (cz_kernel_dilate h eta).
Hypothesis nf : cz_newtonian_field G A eta a.
Variables (i j : 'I_m).
Local Notation Kern h := (cz_kernel_difference_at (A i j) h).

(** Source for [cz_gradient_weak]: blueprint thm:weak,
    eq:weak:L2 and OpenAI Lemma 2.4. The mass of the smoothed
    trace controls the square estimate for every scale. *)
Theorem cz_gradient_weak :
  (0 < m)%N ->
  exists W, 0 <= W /\
    forall (mu : set X -> \bar R) (K E : set X) (U : X -> R) (h t M L : R),
    is_measure mu -> (forall A, borel_set A -> measure_measurable mu A) ->
    compact K -> (mu setT <= M%:E)%E ->
    (forall z x, K z -> E x -> mdist z x <= L) ->
    0 < t -> 0 < h -> h <= 1 ->
    (forall x, E x -> is_measure_integral mu (real_total_integrand
      (fun y => Kern h (x-y)*chi K y)) (U x)%:E) ->
    (vol [set x | E x /\ (t < `|U x|)%R] <= (W*M/t)%:E)%E.
Proof.
move=> mp.
exact (cz_regularised_weak mp (cz_matrix_exterior nf i j)
  (cz_matrix_smooth nf i j 1%N) (sqr_ge0 (a+a))
  (fun h hp h1 => cz_gradient_square nf hp h1 i j)).
Qed.

End GradientWeak.
