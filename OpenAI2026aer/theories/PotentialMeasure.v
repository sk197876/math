(** OpenAI (2026), Lemma 2.4. Finite positive measures on
    Euclidean space and their integrals on continuous tests. *)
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
From Federer Require Import MeasureIntegralUniqueness StieltjesDistributionFunction
  BorelFunctionUP BorelFunctionBasic MeasureSplit.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial WeightedCancellation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialMeasure.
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

(** Source for [aer_finite_measure]: blueprint lt:potential.
    Each positive measure in a difference has finite total mass.
    Borel regularity refers to the Euclidean metric. *)
Record aer_finite_measure := {
  aer_measure_value : set X -> \bar R;
  aer_mass : R;
  aer_measure_law : is_measure aer_measure_value;
  aer_measure_regular : is_borel_regular_measure aer_measure_value;
  aer_mass_value : aer_measure_value setT = aer_mass%:E
}.

(** Source for [aer_integral_value]: blueprint lt:potential.
    Use the real value of the integral when finite. Every use
    on a test is accompanied by the corresponding graph law. *)
Definition aer_integral_value (mu : set X -> \bar R) (f : V -> R) :=
  xget 0 [set b : R | integral mu f b].

(** Source for [aer_integral_value_eq]: blueprint lt:potential.
    The integral graph determines its value uniquely. *)
Lemma aer_integral_value_eq (mu : set X -> \bar R) (f : V -> R) (b : R) :
  integral mu f b -> aer_integral_value mu f = b.
Proof.
move=> fi.
have gi : integral mu f (aer_integral_value mu f).
  exact (@xgetPex _ 0 [set z : R | integral mu f z] (ex_intro _ b fi)).
by have eq := measure_integral_unique gi fi; injection eq.
Qed.

Variable P : aer_finite_measure.
Local Notation mu := (aer_measure_value P).
Local Notation mm := (aer_measure_law P).
Local Notation bm := (aer_measure_regular P).

(** Source for [aer_mass_nonnegative]: blueprint lt:potential. *)
Lemma aer_mass_nonnegative : 0 <= aer_mass P.
Proof. by move: (measure_nonnegative mm setT); rewrite (aer_mass_value P) lee_fin. Qed.

(** Source for [aer_measure_test]: blueprint eq:lt:gradient-equation.
    A continuous test with bounded support is summable for every
    such measure. *)
Lemma aer_measure_test (s : R) (f : V -> R) :
  cont f -> cz_supported s f -> integral mu f (aer_integral_value mu f).
Proof.
move=> cf off.
pose K := @Build_smooth_compact_set R V N hN (fun _ => True)
  [set x : V | N (x-0) <= s] (fun _ _ => I)
  (@finite_norm_closed_ball_compact R V m e (@coordinate_basisP R m) N hN 0 s).
have borel A : @borel_set (real_norm_metric_space hN) A -> measure_measurable mu A.
  move=> ba; apply: (borel_regular_borel_measurable mm bm).
  exact (borel_function_preimage
    (continuous_borel_function (@euclidean_distribution_inner_to_norm R m)) ba).
have finite C : @compact (real_norm_metric_space hN) C -> (mu C < +oo)%E.
  move=> _; apply: (le_lt_trans (measure_mono mm (subsetT C))).
  by rewrite (aer_mass_value P) ltry.
have supp : forall x, ~ smooth_compact_carrier K x -> f x = 0.
  move=> x nx; apply: off; rewrite ltNge; apply/negP=> le.
  by apply: nx; rewrite /K /= subr0.
have [b bi] := @norm_compact_scalar_summable R V N hN mu mm borel finite K f cf supp.
by rewrite (aer_integral_value_eq bi).
Qed.

(** Source for [aer_measure_test_bound]: blueprint lt:potential,
    eq:lt:new-potential-bounds. Compare against a constant on
    the whole space with respect to the finite measure. *)
Lemma aer_measure_test_bound (f : V -> R) (b c : R) :
  integral mu f b -> (forall x, `|f x| <= c) -> `|b| <= c * aer_mass P.
Proof.
move=> bi le.
have ci := cz_constant_integral mm c (measure_measurable_whole mm) (aer_mass_value P).
apply: (cz_integral_bound mm bi ci)=> x.
by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) I) mulr1; exact: le.
Qed.

End PotentialMeasure.
