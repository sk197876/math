(** OpenAI (2026), Lemma 2.4. The gradient equation on the ball
    of radius four, tested on reflected translates. *)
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
  ReflectedTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialGradient.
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

(** Source for [aer_gradient_equation]: blueprint eq:lt:gradient-equation.
    Pass all derivatives to a compactly supported smooth test.
    The term with no derivative acquires the minus sign. *)
Definition aer_gradient_equation :=
  forall (j : 'I_m) (f : V -> R) (u : 'I_m -> V -> R) (s : R),
    smooth f -> s < 4 -> cz_supported s f ->
    (forall i, cz_partial i f (u i)) ->
    act v (u j) = \sum_i act (F i j) (u i) - act (g j) f.

(** Source for [aer_gradient_cost]: blueprint eq:lt:gradient-equation.
    Sum the masses of the data in the gradient equation. *)
Definition aer_gradient_cost :=
  \sum_j (\sum_i sizev (F i j) + sizev (g j)).

(** Source for [aer_gradient_cost_nonnegative]: blueprint
    eq:lt:gradient-equation. *)
Lemma aer_gradient_cost_nonnegative : 0 <= aer_gradient_cost.
Proof.
apply: sumr_ge0=> j _; apply: addr_ge0; last exact: aer_signed_mass_nonnegative.
by apply: sumr_ge0=> i _; exact: aer_signed_mass_nonnegative.
Qed.

(** Source for [aer_translate_summable]: blueprint lt:potential.
    Reflecting a compactly supported continuous test preserves
    summability for every finite measure. *)
Lemma aer_translate_summable (x : V) (f : V -> R) (s : R) :
  smooth f -> cz_supported s f -> summ (fun y => f (x-y)).
Proof.
move=> sf off P.
exact (aer_measure_test P (norm_class_continuous (aer_reflection_smooth x sf 0%N))
  (@aer_reflection_support R m f x s off)).
Qed.

(** Source for [aer_gradient_translate]: blueprint eq:lt:gradient-equation.
    The sign of the reflected derivative cancels the sign from
    the distributional derivative. *)
Lemma aer_gradient_translate (j : 'I_m) (x : V) (f : V -> R) (u : 'I_m -> V -> R) :
  aer_gradient_equation -> N x < 2 ->
  smooth f -> cz_supported 1 f ->
  (forall i, smooth (u i)) -> (forall i, cz_supported 1 (u i)) ->
  (forall i, cz_partial i f (u i)) ->
  act v (fun y => u j (x-y)) =
    \sum_i act (F i j) (fun y => u i (x-y)) + act (g j) (fun y => f (x-y)).
Proof.
move=> eq near sf off su ou pu.
have small : (3 : R) < 4 by rewrite ltr_nat.
have id := eq j (fun y => f (x-y)) (fun i y => -u i (x-y)) 3
  (aer_reflection_smooth x sf) small (aer_unit_test_off near off)
  (fun i => aer_reflection_partial x sf (pu i)).
have neg w i := aer_act_negate w (aer_translate_summable x (su i) (ou i)).
have sum : \sum_i act (F i j) (fun y => -u i (x-y)) =
    - \sum_i act (F i j) (fun y => u i (x-y)).
  by rewrite -sumrN; apply: eq_bigr=> i _; rewrite neg.
by rewrite (neg v j) sum -opprD in id; apply: oppr_inj.
Qed.

End PotentialGradient.
