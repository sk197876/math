(** OpenAI (2026), Lemma 7.2. Restriction of the first moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight TubeTilt SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import CriticalManifoldClassLaws EuclideanSubmanifoldUP
  EuclideanRectangularAdjoint NormLinearDomainLaws InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedJet GluedMinimal GluedProper
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior.
From OpenAI2026aer Require Import FailureChartFacts FailureWindowFit FailureGraphControl
  FailurePairs TiltBlock ShapeTrace.
From Federer Require Import TensorUP Bilinear LipschitzUP.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureFiniteCharacteristicIntegral
  PartialExtendedOrderLoci RealMetricBackground CharacteristicFunctionUP
  CharacteristicFunctionSealed FiniteCoverMeasureBounds FiniteSetEnumerationSplit
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureDensity MeasureSubsetIntegral MeasureUpperIntegralMonotone
  PartialZeroExtension PartialFunctionBasic SummableRealFunctionUP
  RealTotalCharacteristicBounds RestrictedIntegralIdentity MeasureRestriction
  RadonMeasureUP RadonSupport MeasureSupport.
From Federer Require Import MeasureIntegralAlmostEquality MeasureAlmostBasic
  SummableRealArithmetic MeasureFiniteClosure RealSubsetIntegralGraph.
From Allard Require Import AllardBesicovitchMeasures.
From OpenAI2026aer Require Import FluxWeight MassLinear BundleIntegrals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitRestriction.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_failure_split_crop]: blueprint eq:ce:moment.
    A test on C may be restricted to the smaller set A
    if it vanishes on the remaining support. *)
Lemma aer_failure_split_crop (mu : set X -> \bar R) (C A : set X)
    (f : X -> R) b :
    is_measure mu -> measure_measurable (measure_restrict mu C) A ->
    (forall x, measure_support mu x -> C x -> ~ A x -> f x = 0) ->
    int (measure_restrict mu C) f b ->
    int (measure_restrict (measure_restrict mu C) A) f b.
Proof.
move=> mm ma off hi.
have mc := measure_restrict_is_measure mm C.
apply: (@restricted_integral_zero_extension_iff R X _ mc A _ _ ma).2.
apply: (measure_integral_almost_equal mc hi).
apply: (measure_null_subset mm _ (allard_support_complement_null mm)).
move=> x [cx outside] sx; apply: outside.
exists (f x)%:E; split; first by rewrite real_total_integrand_graph.
case: (pselect (A x))=> ax.
- by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
by rewrite partial_function_zero_extension_off // (off x sx cx ax).
Qed.

(** Source for [aer_failure_split_trim]: blueprint eq:ce:moment.
    A test on C may be restricted to the smaller set A
    if it vanishes on the remaining support. *)
Lemma aer_failure_split_trim (mu : set X -> \bar R) (C A : set X)
    (f : X -> R) b :
    is_measure mu -> A `<=` C -> measure_measurable mu A ->
    (forall x, measure_support mu x -> C x -> ~ A x -> f x = 0) ->
    int (measure_restrict mu C) f b ->
    int (measure_restrict mu A) f b.
Proof.
move=> mm sub ma off hi.
have mc := measure_restrict_is_measure mm C.
have eqn : measure_restrict mu A = measure_restrict (measure_restrict mu C) A.
  by apply: funext=> E; rewrite /measure_restrict setIA (setIidr sub).
rewrite eqn.
exact (aer_failure_split_crop mm (measure_restrict_measurable C ma) off hi).
Qed.

Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation mu := (@local_varifold_weight R n m U V).
Hypotheses (ou : open U) (var : allard_local_varifold V).

(** Source for [aer_failure_split_pay]: blueprint ce:failed.
    Compare a weighted mass on the bundle with a first
    moment and an error integrated on the weight. Neither
    comparison is required off the support. *)
Theorem aer_failure_split_pay (C : set L) (A : set X)
    (f : L -> R) (g : X -> R) b :
    measure_measurable mu A ->
    int (measure_restrict mu A) g b ->
    (forall z, measure_support V z -> C z ->
      A (pos z) /\ f z <= g (pos z)) ->
    (forall x, U x -> measure_support mu x -> A x -> 0 <= g x) ->
    (measure_with_density V (real_total_integrand f) C <= b%:E)%E.
Proof.
move=> ma hi cmp pos0.
have mm := local_varifold_weight_is_measure var.
have ext := (@restricted_integral_zero_extension_iff R X mu mm A _ b%:E ma).1 hi.
have whole := (@aer_restricted_integral R X A mu g b).1 ext.
have pull := aer_flux_weight_pullback ou var whole.
have eqn := measure_upper_integral_unique (measure_upper_integral_specification _ _)
  pull.2.1.
rewrite (measure_with_density_laws _ _ _) -eqn.
apply: (measure_upper_integral_monotone var.1).
apply: (measure_almost_everywhere_mono var.1 _
  (radon_support_complement_null var.1 var.2))=> z sz.
have [ux sx] := @aer_bundle_support R n m U V var z sz.
case: (pselect (C z))=> cz.
- have [az le] := cmp z sz cz.
  exists (f z)%:E,(g (pos z))%:E; split.
  + by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite real_total_integrand_graph /aer_restricted_real (asboolT az) lee_fin.
exists 0%E,(aer_restricted_real A g (pos z))%:E; split.
- by rewrite partial_function_zero_extension_off.
rewrite real_total_integrand_graph lee_fin /aer_restricted_real.
by case: asboolP=> // hit; split=> //; exact (pos0 _ ux sx hit).
Qed.
End FailureSplitRestriction.
