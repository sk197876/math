(** OpenAI (2026), Lemma 2.5. Realise a nonnegative integrable
    count as the density of a finite measure. *)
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
From Federer Require Import MeasureDerivationContext DerivationExistence DerivationIntegral
  MeasureDerivates AbsoluteContinuousPart MeasureAlmostBasic MeasureAlmostUP
  MeasureSubsetIntegral CoveringFiniteLimitBounds CoveringRelationLimits
  NoncenteredBallRelations EuclideanNoncenteredVitali PartialFunctionUP
  ExtendedRealOrderTopology PartialFunctionBasic.
From Federer Require Import MetricDiameterUP MetricDiameter CenteredBallRelations
  EuclideanApproximateContext.
From Federer Require Import MeasureDensity RealFiniteDensityIntegral
  PartialExtendedOrderLoci RealTotalCharacteristicBounds DensityBorelRegular
  SummableDensityMass NonnegativeDensityOriginalDerivate MeasurableFunctionUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic.
From Federer Require Import RealSubsetIntegralGraph LatticeL1ApproximationLaws.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountMeasure.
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

Local Notation valL := (@aer_integral_value R m vol).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Local Notation wt f := (measure_with_density vol (real_total_integrand f)).
Local Notation sm f := (summable_real_functions vol f).
Variable f : V -> R.
Hypotheses (sf : sm f) (fn : forall x, 0 <= f x).

(** Source for [aer_count_measure_mass]: blueprint lt:scalar
    and Federer 2.4.10, p. 85. Determine the total mass before
    using the measure in the potential estimate. *)
Lemma aer_count_measure_mass : wt f setT = (valL f)%:E.
Proof.
have hi := summable_density_measurable_mass mv sf (measure_measurable_whole mv).
have fi := (@real_subset_integral_total R X vol setT f f _ (fun _ _ => erefl)
  (fun _ no => False_rect _ (no I))).1 hi.
have [b bi] := sf.
by rewrite (aer_integral_value_eq bi); exact (measure_integral_unique fi bi).
Qed.

(** Source for [aer_count_measure]: blueprint lt:scalar.
    A measure with summable nonnegative density is Borel regular. *)
Definition aer_count_measure : meas.
Proof.
refine (@Build_aer_finite_measure R m (wt f) (valL f) _ _ aer_count_measure_mass).
- exact (measure_with_density_is_measure mv (real_total_nonnegative_almost mv fn)).
have [b bi] := sf.
exact (density_is_borel_regular (derivation_context_measure (euclidean_approximate_context R m))
  (measure_with_density_laws vol _) bi.1 (real_total_nonnegative_almost mv fn)).
Defined.

(** Source for [aer_count_measure_density]: blueprint eq:lt:count-exception
    and Federer 2.9.8, p. 156. The representative obtained by
    differentiating agrees with the count almost everywhere. *)
Lemma aer_count_measure_density :
  measure_almost_everywhere vol [set x | aer_measure_density aer_count_measure x = f x].
Proof.
have point := summable_nonnegative_density_original_derivate (euclidean_approximate_context R m) sf fn.
have both := measure_almost_everywhere_and mv (aer_measure_density_ae aer_count_measure) point.
apply: (measure_almost_everywhere_mono mv _ both)=> x [[a _] b].
by have eq := partial_function_single_valued a b; injection eq.
Qed.

(** Source for [aer_count_measure_test]: blueprint eq:lt:gradient-equation.
    The area formula gives the same integral against the
    count as a weighted Lebesgue integral. *)
Lemma aer_count_measure_test (g : V -> R) (s : R) :
  cont g -> cz_supported s g ->
  int (fun x => g x*f x) (valm aer_count_measure g).
Proof.
move=> cg og.
have [b bi] := sf.
have [a ai] := cz_compact_integral cg og.
have pos := real_total_nonnegative_almost mv fn.
exact ((@real_finite_density_integral_iff R X vol (wt f) mv f g
  (measure_with_density_laws vol _) bi.1 pos ai.1 _).1 (aer_measure_test aer_count_measure cg og)).
Qed.
End CountMeasure.
