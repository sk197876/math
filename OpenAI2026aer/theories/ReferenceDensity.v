(** OpenAI (2026), Lemma 2.5. Integrate with respect
    to the reference measure in coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP SummableRealFunctionUP
  CompactSupportFunctionUP RadonMeasureUP RadonCompactScalarIntegral.
From CalderonZygmund1952 Require Import CompactPartial.
From Federer Require Import FiniteDensityIntegralTransformation CountablyMeasurableBasic
  MeasureDensityUP MeasureDensity RealFiniteDensityIntegral MeasureIntegralGraphEquivalence
  PartialFunctionUP MeasureSubsetIntegral RealSubsetIntegralGraph SummableDensityMass
  MeasureAlmostBasic MeasureSplit.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialGradient PotentialWeakSum CountMeasure CountAction CountPotential
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea ScalarTests CountBall ScalarVolume.
From Federer Require Import BorelContinuousRegion.
From Federer Require Import RealTotalCharacteristicBounds CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureCharacteristicIntegral EuclideanClosedBallCompact
  RadonBorelRegularity BorelRegularMeasureUP.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

From Federer Require Import PartialFunctionBasic DensityCharacteristicIntegral PartialDensityProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ReferenceDensity.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation bv := (euclidean_lebesgue_borel_regular R m).
Local Notation W := (omega * (2:R)^+m).
Local Notation U b := [set x : X | N x < b].
Local Notation inner := (U (2:R)%R).
Local Notation outer := (U (4:R)%R).

Local Notation sm f := (summable_real_functions vol f).
Local Notation wt f := (measure_with_density vol (real_total_integrand f)).
Local Notation intm mu g z := (is_measure_integral mu (real_total_integrand g) z%:E).
Variable h : V -> R.
Hypotheses (sh : sm h) (hn : forall x, 0 <= h x).

(** Source for [aer_density_integral_total]: blueprint
    eq:lt:count-area and Federer 2.4.10, p. 85. The weight
    may contain the fibre count. Its measurability with
    respect to the reference measure suffices. *)
Lemma aer_density_integral_total (g : V -> R) (w : R) :
  intm (wt h) g w -> int (fun x => g x * h x) w.
Proof.
move=> gi.
pose P := aer_count_measure sh hn.
have mm : is_measure (wt h) := aer_measure_law P.
have bm : is_borel_regular_measure (wt h) := aer_measure_regular P.
have finite : (wt h setT < +oo)%E by rewrite (aer_count_measure_mass sh) ltry.
have count := finite_measurable_set_countably_measurable
  (measure_measurable_whole mm) finite.
have [b bi] := sh.
have pos : measure_almost_everywhere vol [set x |
    exists r : R, 0 <= r /\ partial_function_graph (real_total_integrand h) x r%:E].
  apply: (measure_almost_everywhere_mono mv _ (measure_almost_everywhere_true mv))=> x _.
  exists (h x); split; first exact (hn x).
  by apply/real_total_integrand_graph.
have total := measure_integral_graph_equivalent
  (@real_total_embedding_graph R X g) gi.
have mul := (@finite_density_arbitrary_real_weight_integral_iff R X vol (wt h) mv bv bm
  (real_total_integrand h) g (measure_with_density_laws vol _) bi.1 pos count w%:E).1 total.
apply: (@measure_integral_graph_equivalent R X vol _ _ _ _ mul)=> x z.
rewrite -(real_finite_density_product_graph g h) !partial_density_product_graph.
split=> [[r [t [gr rest]]] | [r [t [gr rest]]]]; exists r,t; split=> //.
- exact ((@real_total_embedding_graph R X g x r).2 gr).
exact ((@real_total_embedding_graph R X g x r).1 gr).
Qed.

(** Source for [aer_density_reference]: blueprint lt:new-chart-volume.
    Only values in the open ball enter the integral. *)
Lemma aer_density_reference (a : V -> R) :
  (forall x, outer x -> h x = a x) -> aer_scalar_reference a (wt h).
Proof.
move=> ha g z off gi.
have eq : (fun x => g x * a x) = (fun x => g x * h x).
  apply: funext=> x; case: (pselect (outer x))=> ux.
  - by rewrite ha.
  by rewrite off // !mul0r.
by rewrite eq; exact (aer_density_integral_total gi).
Qed.
End ReferenceDensity.
