(** O'Neil (1963), Definition 2.1 and Theorem 2.6. A power bound
    for the decreasing average bounds the ordinary power integral
    of the represented function. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealNormUP NormMetric ExtendedRealOrderTopology RealPower RealPowerContinuity
  MeasureUP MeasureBasic CountablyMeasurableUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison MeasureNonnegativeLowerIntegral MeasureIntegralUniqueness
  MeasureAbsoluteSummability MeasurableFunctionUP MeasurableGraphEquivalence MeasurableRealEmbedding
  PartialExtendedOrderLoci PartialAbsolutePartsGraph SummableRealFunctionUP
  TotalScalarLpUP TotalScalarMeasurability TotalScalarCutoff
  ExtendedLatticeDensity RealTotalCharacteristicBounds LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity RearrangedPositiveDensityLaws
  RearrangedPrimitive RearrangedPowerIntegral.
From Zygmund1959 Require Import WeightedHardyMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAveragePowerTransfer.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R) (p : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation D := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation A := (@oneil_1_2_rearranged_average R X mu f).
Local Notation star t := (fine (D t)).
Local Notation source := (fun t => real_power (star t) p).
Local Notation average := (total_scalar_cutoff P (fun t => real_power (fine (A t)) p)).
Local Notation int f := (real_total_integrand f).

Theorem oneil_2_6_decreasing_average_power_to_original (a B : R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < p -> 0 < a -> (A a < +oo)%E -> is_measure_integral L (int average) B%:E ->
  exists v : R, is_measure_integral mu (int (fun x => real_power `|f x| p)) v%:E /\
    0 <= v /\ v <= B.
Proof.
move=> measure_mu count_mu levels p0 a0 finite_a integral.
have [avg_finite density_finite] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels a0 finite_a.
have density_measurable := @oneil_1_5_positive_rearranged_density_measurable R X mu f measure_mu levels.
have star_measured := @fine_density_measurable R R L LM D density_measurable.
have star0 t : 0 <= star t.
  apply: fine_ge0; rewrite /oneil_1_5_positive_rearranged_density.
  by case: ifP=> _; [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
have source_measured := @zygmund_I_9_16_nonnegative_power_measurable R p _ p0 star0 star_measured.
have embedding := measurable_total_real_embedding LM (total_scalar_real_measurable LM source_measured).
have measured : is_measure_measurable_function L (int source).
  apply: (measurable_function_graph_equivalent _ embedding)=> t z.
  by rewrite real_total_integrand_graph.
have pointwise t : source t <= average t.
  case: (pselect (P t))=> at_t.
  - have compare := @oneil_1_2_rearrangement_below_average R X mu f t at_t.
    have equal : D t = @oneil_1_2_rearrangement R X mu f t
      by rewrite /oneil_1_5_positive_rearranged_density at_t.
    rewrite -equal -(fineK (density_finite t)) -(fineK (avg_finite t at_t)) lee_fin in compare.
    by rewrite (total_scalar_cutoff_on _ at_t); exact: real_power_monotone (star0 t) compare p0.
  have outside : ~~ (0 < t) by apply/negP.
  by rewrite (total_scalar_cutoff_off _ at_t) /oneil_1_5_positive_rearranged_density
    (negPf outside) fine0 real_power_zero_base ?gt_eqF.
have dominates : measure_almost_everywhere L (partial_extended_le_locus
    (partial_extended_function_absolute_value (int source)) (int average)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (`|source t|)%:E,(average t)%:E; split.
  - exists (source t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin (ger0_norm (real_power_nonnegative _ _)); exact: pointwise.
have sum_average : is_measure_summable L (int average) by exists B.
have [v int_v] := (@measure_dominated_summable R R L LM _ _ measured sum_average dominates).1.
exists v; split.
  exact: ((@oneil_2_2_equal_rearranged_power_integral R X mu f p v%:E
    measure_mu count_mu levels p0 density_finite).2 int_v).
split.
- have lower := @measure_lower_integral_nonnegative R R L LM _
    (@real_total_nonnegative_almost R R L LM _ (fun t => real_power_nonnegative (star t) p)).
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) int_v.2.2) lee_fin in lower.
rewrite -lee_fin; apply: (@measure_integral_monotone R R L LM _ _ _ _ int_v integral).
apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
exists (source t)%:E,(average t)%:E; by rewrite !real_total_integrand_graph lee_fin; split=> //; split.
Qed.

End RearrangedAveragePowerTransfer.
