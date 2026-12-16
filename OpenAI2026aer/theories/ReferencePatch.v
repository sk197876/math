(** OpenAI (2026), Lemma 2.5. Restrict a continuous
    density to a compact part of a coordinate domain. *)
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
  MeasureAlmostBasic.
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

From Federer Require Import BVCurveMeasurable BorelMeasureAgreement EuclideanLebesgueCompactInner
  StieltjesDaniellIntegral PartialZeroExtension BorelFamilyBasic.
From OpenAI2026aer Require Import RealIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ReferencePatch.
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
Local Notation line := (real_line_metric R).
Variable P : set X.
Variable a : V -> R.
Hypotheses (cp : compact P)
  (ca : forall x, P x -> {for x, continuous (a : X -> line)})
  (pos : forall x, P x -> 0 <= a x).

(** Source for [aer_reference_weight]: blueprint lt:new-chart-volume. *)
Definition aer_reference_weight (x : V) := if pselect (P x) then a x else 0.
Local Notation h := aer_reference_weight.
(** Source for [aer_reference_weight_on]: blueprint lt:new-chart-volume. *)
Lemma aer_reference_weight_on x : P x -> h x = a x.
Proof. by move=> px; rewrite /h; case: pselect. Qed.

(** Source for [aer_reference_weight_off]: blueprint lt:new-chart-volume. *)
Lemma aer_reference_weight_off x : ~ P x -> h x = 0.
Proof. by move=> px; rewrite /h; case: pselect. Qed.

(** Source for [aer_reference_weight_nonnegative]: blueprint
    lt:new-chart-volume. *)
Lemma aer_reference_weight_nonnegative x : 0 <= h x.
Proof. by rewrite /h; case: pselect=> //; exact: pos. Qed.

(** Source for [aer_reference_weight_summable]: blueprint
    eq:lt:count-area. Compactness gives a bound for the density
    without any assertion about its size outside P. *)
Lemma aer_reference_weight_summable : sm h.
Proof.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X) cp).
have bh : is_borel_function (h : X -> line) :=
  @borel_continuous_region_extension X line P a 0 bp ca.
have mh := borel_map_measure_measurable mv bv bh.
have cc : {within P, continuous (a : X -> line)}.
  by apply: continuous_in_subspaceT=> x px; exact (@ca _ (set_mem px)).
have [C bound] := @compact_real_bounded R (a @` P) (continuous_compact cc cp).
have mp := borel_regular_borel_measurable mv bv bp.
have fp := radon_compact_finite (@euclidean_lebesgue_radon R m) cp.
have cn : 0 <= Num.max 0 C by rewrite le_max lexx.
apply: (aer_bounded_supported mv mp fp cn mh _ aer_reference_weight_off)=> x px.
by rewrite (aer_reference_weight_on px) le_max (bound _ (imageP a px)) orbT.
Qed.
(** Source for [aer_reference_subset]: blueprint eq:lt:count-area.
    Restricting the new measure to a Borel set Z amounts to
    integrating the original density over the intersection. *)
Lemma aer_reference_subset (Z : set X) :
  borel_set Z ->
  is_measure_subset_integral vol (P `&` Z) (real_total_integrand a) (wt h Z).
Proof.
move=> bz.
have zi := summable_density_measurable_mass mv aer_reference_weight_summable
  (borel_regular_borel_measurable mv bv bz).
apply: (measure_integral_graph_equivalent _ zi)=> x t.
case: (pselect (Z x))=> zx; last first.
  have nx : ~ (P `&` Z) x by case.
  by rewrite !partial_function_zero_extension_off.
rewrite partial_function_zero_extension_on; last exact zx.
case: (pselect (P x))=> px.
- have ix : (P `&` Z) x by split.
  by rewrite partial_function_zero_extension_on // !real_total_integrand_graph
    (aer_reference_weight_on px).
have nx : ~ (P `&` Z) x by case.
by rewrite partial_function_zero_extension_off // real_total_integrand_graph
  (aer_reference_weight_off px).
Qed.

(** Source for [aer_reference_measure_eq]: blueprint eq:lt:count-area.
    Equality on Borel sets determines the two outer measures. *)
Lemma aer_reference_measure_eq (mu : set X -> \bar R) :
  is_measure mu -> is_borel_regular_measure mu ->
  (forall Z, borel_set Z ->
    is_measure_subset_integral vol (P `&` Z) (real_total_integrand a) (mu Z)) ->
  mu = wt h.
Proof.
move=> mm bm area.
pose Q := aer_count_measure aer_reference_weight_summable aer_reference_weight_nonnegative.
apply: (@borel_regular_measures_agree R X mu (wt h) mm (aer_measure_law Q)
  bm (aer_measure_regular Q))=> Z bz.
exact (measure_integral_unique (area _ bz) (aer_reference_subset bz)).
Qed.
End ReferencePatch.
