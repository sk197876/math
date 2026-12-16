(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    Integrals over the open inner tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed BVCurveMeasurable BorelFunctionUP BorelFunctionBasic
  MeasurableRealEmbedding.
From mathcomp Require Import normedtype.
From Federer Require Import SummableRealArithmetic MeasureIntegralAlmostEquality
  PushforwardIntegral StieltjesDistributionFunction BoundedSubsetSummability
  MeasurableGraphEquivalence RadonBorelRegularity MeasurableTotalBasic
  BorelRegularMeasureUP.

From Federer Require Import MeasureDensity RealFiniteDensityIntegral
  PartialExtendedOrderLoci CompactMaximum BorelFiniteRealProduct
  RealTotalCharacteristicBounds.
From Federer Require Import MeasureSupport RadonMeasureUP RadonSupport TopologicalBorel.
From Federer Require Import PushforwardMeasurableSets MeasureFiniteCharacteristicIntegral
  MeasureIntegralUniqueness CharacteristicBorel.
From OpenAI2026aer Require Import RealIntegrals WeightedImage.

From Federer Require Import SummableIncreasingLimits GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass.

From OpenAI2026aer Require Import MassLinear CutMoments BundleIntegrals.
From Federer Require Import RealPower RealPowerContinuity RestrictedIntegralIdentity
  PartialZeroExtension MeasureRestriction MeasureSubsetIntegral.
From OpenAI2026aer Require Import RadialIntegrability BundleRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InnerRestriction.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variables (U S : set X) (p : X -> X).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation line := (real_line_metric R).
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).


Variable K : set X.
Local Notation Z := (base @^-1` K).
Hypotheses (ck : compact K) (ks : K `<=` S) (mz : measure_measurable V Z).
Variable D : set L.
Hypotheses (md : measure_measurable V D) (sub : D `<=` Z).

(** Source for [aer_inner_restriction]: blueprint in:finish,
    eq:in:selectedenergy and eq:in:highermoment. Restrict a
    continuous nonnegative function to a measurable subset of the
    bundle above K. *)
Theorem aer_inner_restriction (f : L -> line) :
  continuous f -> (forall z, 0 <= f z) ->
  summable_real_functions (measure_restrict V D) f.
Proof.
move=> cf pos.
have sum := aer_bundle_cut_summable var proper ck ks mz cf.
have meas := aer_cut_measurable var.1 (radon_borel_regular var.1 var.2) md
  (continuous_subspaceT cf).
have high z : `|aer_restricted_real D f z| <= aer_restricted_real Z f z.
  rewrite /aer_restricted_real; case: asboolP=> dz.
  - by rewrite (asboolT (sub dz)) (ger0_norm (pos z)).
  by rewrite normr0; case: asboolP=> //; exact: pos.
have [b ib] := aer_summable_by_comparison var.1 meas sum high.
exists b; apply: (@restricted_integral_zero_extension_iff R L V var.1 D _ _ md).2.
exact: ((@aer_restricted_integral R L D V f b).2 ib).
Qed.

(** Source for [aer_inner_power]: blueprint in:finish,
    eq:in:highermoment. Here the exponent is an arbitrary positive
    real number. *)
Lemma aer_inner_power (f : L -> line) (b : R) :
  continuous f -> (forall z, 0 <= f z) -> 0 < b ->
  summable_real_functions (measure_restrict V D) (fun z => real_power (f z) b).
Proof.
move=> cf pos b0.
exact (aer_inner_restriction (real_power_continuous_comp cf pos b0)
  (fun _ => real_power_nonnegative _ _)).
Qed.

End InnerRestriction.
