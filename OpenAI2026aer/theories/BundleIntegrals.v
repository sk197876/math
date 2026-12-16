(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Integrals supported over a compact subset of the base. *)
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
  AllardCompactnessStatement AllardLocalLimitStationary.
From OpenAI2026aer Require Import ProjectionMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BundleIntegrals.
Variables (R : realType) (X : topologicalType) (mu : set X -> \bar R).
Hypotheses (hm : is_measure mu) (rad : is_radon_measure mu).
Local Notation line := (real_line_metric R).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_continuous_on_support_summable]: blueprint
    lt:curvedvariation, paragraph following item:lt:cv:scaled.
    On the support of the measure, f vanishes outside a compact set. *)
Theorem aer_continuous_on_support_summable (K : set X) (f : X -> line) :
  compact K -> continuous f ->
  (forall x, measure_support mu x -> ~ K x -> f x = 0) ->
  summable_real_functions mu f.
Proof.
move=> ck cf off.
have cn : continuous (fun x : line => (`|x| : line)) := norm_continuous.
have norm : continuous (fun x => (`|f x| : line)) by move=> x; exact (continuous_comp (cf x) (cn _)).
have [M [m0 bound]] := @aer_compact_weight_bound R X (fun x => `|f x|)
  (fun x => normr_ge0 (f x)) norm K ck.
have law := @CharacteristicFunction.laws R X K.
have mf := @aer_borel_real_integrand R X mu hm rad f (continuous_borel_function cf).
apply: (@bounded_supported_partial_summable R X mu _ K _ M hm
  (radon_compact_measurable hm rad ck) (radon_compact_finite rad ck) law m0 mf).
apply: (@measure_almost_everywhere_mono R X mu hm (measure_support mu) _ _
  (radon_support_complement_null hm rad))=> x sx.
exists (f x); split; first by apply/real_total_integrand_graph.
case: (pselect (K x))=> kx.
- by rewrite (characteristic_on_set law kx) mulr1; exact: bound.
by rewrite (off x sx kx) normr0 (characteristic_off_set law kx) mulr0.
Qed.

(** Source for [aer_integral_bound_on_support]: blueprint
    lt:curvedvariation, item:lt:cv:scaled. Apply Federer (1969),
    2.4.4(5), p. 82, to the two signs. *)
Theorem aer_integral_bound_on_support (f g : X -> R) a b C :
  int f a -> int g b ->
  (forall x, measure_support mu x -> `|f x| <= C * g x) -> `|a| <= C*b.
Proof.
move=> fi gi high.
have up := @real_total_integral_scale R X mu hm g b C gi.
have low := @real_total_integral_scale R X mu hm f a (-1) fi.
have full := radon_support_complement_null hm rad.
rewrite ler_norml; apply/andP; split.
- rewrite -lerNl -mulN1r -lee_fin.
  apply: (summable_total_integral_le_almost hm low up).
  apply: (measure_almost_everywhere_mono hm _ full)=> x sx.
  have hx := high x sx.
  by rewrite /= mulN1r lerNl; rewrite ler_norml in hx; exact: (andP hx).1.
rewrite -lee_fin; apply: (summable_total_integral_le_almost hm fi up).
apply: (measure_almost_everywhere_mono hm _ full)=> x sx.
by have hx := high x sx; rewrite ler_norml in hx; exact: (andP hx).2.
Qed.
End BundleIntegrals.
Section CompactBase.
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

(** Source for [aer_bundle_summable]: blueprint lt:curvedvariation,
    paragraph following item:lt:cv:scaled. Use the compact inverse
    image under the projection restricted to the support. *)
Theorem aer_bundle_summable (K : set X) (f : L -> line) :
  compact K -> K `<=` S -> continuous f ->
  (forall z, ~ K (base z) -> f z = 0) ->
  summable_real_functions V f.
Proof.
move=> ck ks cf off.
pose C := (U `&` measure_support mu) `&` (p @^-1` K).
have cu : C `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U C (@proper K ck ks) cu.
apply: (aer_continuous_on_support_summable var.1 var.2 pre cf)=> z sz out.
apply: off=> kz; apply: out.
exact: (conj (@aer_bundle_support R n m U V var z sz) kz).
Qed.
End CompactBase.
