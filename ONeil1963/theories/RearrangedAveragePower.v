(** O'Neil (1963), Lemmas 2.2–2.3, p. 136.
    Apply Hardy's inequality to the actual decreasing rearrangement
    and identify the primitive divided by t with the decreasing average. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import RealNormUP NormMetric ExtendedRealOrderTopology RealPower RealPowerDivision RealPowerContinuity
  MeasureUP MeasureBasic CountablyMeasurableUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic PartialZeroExtension SubsetIntegralNullReplacement
  MeasurableFunctionUP SummableRealFunctionUP TotalScalarLpUP ExtendedLatticeDensity MeasurableRealEmbedding
  TotalScalarCutoff LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity
  RearrangedPositiveDensityLaws RearrangedPrimitive RearrangedPowerIntegral.
From Zygmund1959 Require Import WeightedHardyInequality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAveragePower.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R) (p : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation S := [set t : R | 0 < t].
Local Notation D := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation source := (fun t : R => fine (D t)).
Local Notation avg := (@oneil_1_2_rearranged_average R X mu f).
Local Notation density := (partial_function_total (fun t : R => (D t : extended_real_line R))).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation I t := (`]0,t]%classic : set R).
Local Notation C t := (`[0,t]%classic : set R).

Theorem oneil_2_2_decreasing_average_power_integral (t0 A : R) :
  is_measure mu -> measure_countably_measurable mu setT ->
  (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  1 < p -> 0 < t0 -> (avg t0 < +oo)%E ->
  is_measure_integral mu (real_total_integrand (fun x => real_power `|f x| p)) A%:E ->
  exists v : R, is_measure_subset_integral L S (real_total_integrand (fun t => real_power (fine (avg t)) p)) v%:E /\
    0 <= v /\ v <= real_power (p/(p-1)) p*A.
Proof.
move=> measure_mu count_mu levels p1 positive finite input.
have p0 := lt_trans ltr01 p1.
have [all_finite density_finite] := @oneil_1_2_finite_average_and_density R X mu f t0 measure_mu levels positive finite.
have source0 t : 0 <= source t.
  apply: fine_ge0; rewrite /oneil_1_5_positive_rearranged_density.
  by case: ifP=> _; [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
have measured := @fine_density_measurable R R L LM D
  (@oneil_1_5_positive_rearranged_density_measurable R X mu f measure_mu levels).
have rearranged := (@oneil_2_2_equal_rearranged_power_integral R X mu f p A%:E
  measure_mu count_mu levels p0 density_finite).1 input.
have input_zero : is_measure_integral L (real_total_integrand (total_scalar_cutoff S
    (fun t => real_power t 0 * real_power (source t) p))) A%:E.
  apply: (measure_integral_graph_equivalent _ rearranged)=> t z.
  rewrite !real_total_integrand_graph.
  case: (pselect (S t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t) real_power_zero_exponent mul1r.
  by rewrite (total_scalar_cutoff_off _ at_t) /oneil_1_5_positive_rearranged_density
    (negPf (ltac:(by apply/negP) : ~~(0 < t))) fine0 real_power_zero_base ?gt_eqF.
have [F [_ [prefix [v [weighted [v0 bound]]]]]] := @zygmund_I_9_16_weighted_hardy R p 0 source A
  p1 (ltac:(by rewrite subr_gt0)) source0 measured input_zero.
have prefix_value t : 0 < t -> fine (avg t) = t^-1 * F t.
  move=> pos.
  have current_finite : (avg t < +oo)%E by rewrite -(fineK (all_finite t pos)) ltry.
  have [actual [value _]] := @oneil_1_2_rearranged_primitive R X mu f t measure_mu levels pos current_finite.
  have equivalent x : ~ [set (0:R)] x -> (C t x <-> I t x).
    move=> off; have ne : x != 0 by apply/eqP.
    rewrite set_itvcc set_itvoc; split=> /andP[low high]; apply/andP; split=> //.
    - by rewrite lt_neqAle eq_sym ne low.
    exact: ltW low.
  have D_I := @subset_integral_null_replacement R R L density (C t) (I t) [set (0:R)] _
    LM (lebesgue_scalar_singleton 0) equivalent (actual t (ltW pos) (lexx t)).
  pose value_t := fine (measure_subset_upper_integral L (C t) density).
  have source_I : is_measure_subset_integral L (I t) (real_total_integrand source) value_t%:E.
    apply: (measure_integral_graph_equivalent _ D_I)=> x z.
    case: (pselect (I t x))=> at_x.
    - rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
      change (D x = z <-> (source x)%:E = z).
      by rewrite (fineK (density_finite x)).
    by rewrite !partial_function_zero_extension_off.
  have prefix_equal := EFin_inj (measure_integral_unique source_I (prefix t pos)).
  rewrite (value t pos (lexx t)).
  change (t^-1 * value_t = t^-1 * F t).
  by rewrite prefix_equal.
have F0 t : 0 < t -> 0 <= F t.
  move=> pos.
  have F_relation := prefix_value t pos.
  have avg0 := fine_ge0 (le_trans (@oneil_1_2_rearrangement_nonnegative R X mu f t)
    (@oneil_1_2_rearrangement_below_average R X mu f t pos)).
  have inverse0 : 0 < t^-1 by rewrite invr_gt0.
  by rewrite F_relation -(mulr0 t^-1) (ler_pM2l inverse0) in avg0.
exists v; split.
  apply: (measure_integral_graph_equivalent _ weighted)=> t z.
  case: (pselect (S t))=> pos.
  - rewrite !partial_function_zero_extension_on // !real_total_integrand_graph.
    rewrite prefix_value // real_power_product ?F0 ?invr_ge0 ?ltW //.
    by rewrite sub0r real_power_negative_exponent // real_power_inverse_base.
  by rewrite !partial_function_zero_extension_off.
by split=> //; rewrite subr0 in bound.
Qed.

End RearrangedAveragePower.
