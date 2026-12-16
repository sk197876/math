(** OpenAI (2026), Lemma 2.4. The gradient equation bounds the
    first order term of the convolution at unit scale. *)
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
From Federer Require Import NormFirstTaylorCompactRemainder NormCompactFunctionBound
  EuclideanCoordinateMetric EuclideanCoordinateTopology NormLinearDomainLaws
  ConvexLocalLipschitz LocalSlopeBound.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts WeightedCancellation.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialGradient
  PotentialTaylor PotentialProfile PotentialRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialSlope.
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
Variables (f : V -> R) (u : 'I_m -> V -> R) (C : R).
Hypotheses (test : aer_bounded_test f u 1 C) (eq : aer_gradient_equation v F g).
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation cost := (fun j => (\sum_i sizev (F i j) + sizev (g j))).

(** Source for [aer_column_slope]: blueprint lt:potential.
    The gradient equation expresses each coordinate derivative
    in terms of measures of small mass. *)
Lemma aer_column_slope (j : 'I_m) (x : V) :
  N x < 2 -> `|conv v (u j) x| <= C * cost j.
Proof.
move=> near.
have sf := aer_test_smooth test.
have off := aer_test_supported test.
have su := aer_partial_smooth test.
have ou := aer_partial_supported test.
rewrite (aer_gradient_translate j eq near sf off su ou (aer_test_partial test)).
rewrite [C * _]mulrDr mulr_sumr.
apply: (le_trans (ler_normD _ _)); apply: lerD.
- apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
  exact (aer_act_bound _ (aer_translate_summable x (su i) (ou i))
    (fun y => aer_partial_bound test i (x-y))).
exact (aer_act_bound _ (aer_translate_summable x sf off)
  (fun y => aer_test_bound test (x-y))).
Qed.

(** Source for [aer_gradient_slope]: blueprint lt:potential.
    Bound each coordinate of the increment by its norm before
    summing. The constant contains no mass of v. *)
Lemma aer_gradient_slope (eps : R) (x w : V) :
  N x < 2 -> aer_gradient_cost F g <= eps ->
  `|\sum_i w i * conv v (u i) x| <= C * eps * N w.
Proof.
move=> near small.
apply: (le_trans (ler_norm_sum _ _ _)).
have le := ler_wpM2r (inner_norm_nonnegative hB w) (ler_wpM2l (aer_test_constant test) small).
apply: (le_trans _ le).
rewrite /aer_gradient_cost mulr_sumr mulr_suml; apply: ler_sum=> i _.
rewrite normrM mulrC.
exact (ler_pM (normr_ge0 _) (normr_ge0 _) (aer_column_slope i near)
  (euclidean_coordinate_norm_bound i w)).
Qed.

End PotentialSlope.
