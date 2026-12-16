(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    Restriction to the inverse image of a compact set on the base. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BundleRestriction.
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
Local Notation cut := (aer_restricted_real Z).

(** Source for [aer_bundle_cut_summable]: blueprint in:new-variables,
    eq:in:variables, and st:setting. Properness on the support suffices
    to integrate a continuous function above K. Its extension by zero
    across the boundary of the inverse image may be discontinuous. *)
Theorem aer_bundle_cut_summable (f : L -> line) :
  compact K -> K `<=` S -> measure_measurable V Z -> continuous f ->
  summable_real_functions V (cut f).
Proof.
move=> ck ks mz cf.
pose C := (U `&` measure_support mu) `&` (p @^-1` K).
have cu : C `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U C (@proper K ck ks) cu.
have cn : continuous (fun x : line => (`|x| : line)) := norm_continuous.
have norm : continuous (fun z => (`|f z| : line)) :=
  @continuous_function_composition L line line f (fun x => `|x|) cf cn.
have [M [m0 bound]] := @aer_compact_weight_bound R L (fun z => `|f z|)
  (fun z => normr_ge0 (f z)) norm _ pre.
have law := @CharacteristicFunction.laws R L (pos @^-1` C).
have mc := aer_cut_measurable var.1 (radon_borel_regular var.1 var.2) mz
  (continuous_subspaceT cf).
have mf : is_measure_measurable_function V (real_total_integrand (cut f)).
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding var.1 mc)).
  by move=> z y; rewrite real_total_integrand_graph.
apply: (@bounded_supported_partial_summable R L V _ (pos @^-1` C) _ M var.1
  (radon_compact_measurable var.1 var.2 pre) (radon_compact_finite var.2 pre) law m0 mf).
apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V) _ _
  (radon_support_complement_null var.1 var.2))=> z sz.
exists (cut f z); split; first by apply/real_total_integrand_graph.
rewrite /aer_restricted_real; case: asboolP=> kz.
- have cz : (pos @^-1` C) z := conj (@aer_bundle_support R n m U V var z sz) kz.
  by rewrite (characteristic_on_set law cz) mulr1; exact: bound.
have cz : ~ (pos @^-1` C) z by move=> [_ hit]; exact: kz hit.
by rewrite normr0 (characteristic_off_set law cz) mulr0.
Qed.

End BundleRestriction.
