(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    The input decreasing average and the order-one kernel bound give
    an integrable t^(-3/2) majorant on each positive tail. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normed_module ring.
From Federer Require Import RealMetricBackground RealNormUP NormMetric ExtendedRealOrderTopology
  RealPower RealPowerContinuity MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureSubsetIntegral
  PartialZeroExtension PartialExtendedOrderLoci PartialAbsolutePartsGraph MeasureAbsoluteSummability
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP TotalScalarCutoff
  LebesgueScalarMeasure BorelRegularMeasureUP CovariantMeasureOpenMeasurability.
From ONeil1963 Require Import LorentzSecondaryExponent OrderOneReciprocalWeights PositivePowerTail
  PositiveProfileMeasurability.
From Zygmund1959 Require Import WeightedHardyMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderOneConvolutionTailFinite.
Variables (R : realType) (p alpha K : R) (F G : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation C f t :=
  ((f : real_line_metric R -> real_line_metric R) @ (t : real_line_metric R) --> f t).
Local Notation product := (fun t => F t*G t).
Local Notation cut := (total_scalar_cutoff P).
Local Notation int f := (real_total_integrand f).

Theorem oneil_2_6_fractional_convolution_tail_finite (A a : R) :
  0 < p -> p^-1 = 1/2+alpha -> 0 <= K -> 0 <= A -> 0 < a ->
  (forall t, 0 <= F t) -> (forall t, 0 < t -> 0 <= G t) ->
  (forall t u, 0 < t -> t <= u -> F u <= F t) ->
  (forall t, 0 < t -> C F t) -> (forall t, 0 < t -> C G t) ->
  (forall t, 0 < t -> G t <= K*real_power t (alpha-1)) ->
  is_measure_integral L (int (cut (fun t => real_power (F t) p))) A%:E ->
  exists w : R, is_measure_subset_integral L [set t : R | a < t] (int product) w%:E.
Proof.
move=> p0 exponent K0 A0 a0 F0 G0 decreasing F_cont G_cont kernel energy.
have weak_input : is_measure_integral L (int (cut
    (fun t => real_power t (p/p-1)*real_power (F t) p))) A%:E.
  have zero_weight : (fun t => real_power t (p/p-1)*real_power (F t) p) =
      (fun t => real_power (F t) p).
    by apply: funext=> t; rewrite (divff (lt0r_neq0 p0)) subrr real_power_zero_exponent mul1r.
  by rewrite zero_weight.
have point_bound t (t0 : 0 < t) : F t <= real_power A p^-1*real_power t (-p^-1).
  have weak := @oneil_2_4_decreasing_profile_weak_bound R p p F t A p0 p0 t0 A0 F0 decreasing weak_input.
  have weight0 : 0 < real_power t p^-1 := @real_power_strictly_positive R t p^-1 t0.
  rewrite (divff (lt0r_neq0 p0)) mul1r in weak.
  rewrite real_power_negative_exponent //.
  change (is_true (F t <= real_power A p^-1 / real_power t p^-1)).
  by rewrite ler_pdivlMr // mulrC.
have product_bound t (t0 : 0 < t) :
    product t <= (real_power A p^-1*K)*real_power t (-3/2).
  exact: (@oneil_2_6_fractional_tail_profile_bound R p t alpha (F t) (G t) (real_power A p^-1) K
    exponent t0 (F0 t) (G0 t t0) (point_bound t t0) (kernel t t0)).
pose S := [set t : R | a < t].
have measured_S : measure_measurable L S.
  apply: (@borel_regular_open_measurable R (real_line_metric R) L (lebesgue_scalar_borel_regular R)).
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun u => u) a).
  by move=> u; exact: cvg_id.
have product_cont t (t0 : 0 < t) : C product t.
  exact: (cvgM (F_cont t t0) (G_cont t t0)).
have measured_product := @oneil_2_6_positive_profile_measurable_integrand R S product measured_S
  (fun t at_t => lt_trans a0 at_t) (@zygmund_I_9_16_positive_cutoff_measurable R product product_cont).
have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have tail := @oneil_positive_power_tail_integral R (1/2) a half0 a0.
have exponents : -(1/2:R)-1 = -3/2 by field; rewrite ?pnatr_eq0.
rewrite exponents in tail.
have cut_power : is_measure_integral L (int (total_scalar_cutoff S (fun t => real_power t (-3/2))))
      (((1/2)^-1)*real_power a^-1 (1/2))%:E.
  apply: (measure_integral_graph_equivalent _ tail)=> t z.
  exact: (total_scalar_cutoff_integrand_graph S (fun t => real_power t (-3/2)) t z).
pose c := real_power A p^-1*K.
pose majorant t := c * total_scalar_cutoff S (fun t => real_power t (-3/2)) t.
have integral := @real_total_integral_scale R R L LM _ _ c cut_power.
have sum_majorant : is_measure_summable L (int majorant).
  by exists (c*((1/2)^-1*real_power a^-1 (1/2))).
have dominates : measure_almost_everywhere L (partial_extended_le_locus
    (partial_extended_function_absolute_value (int (total_scalar_cutoff S product))) (int majorant)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (`|total_scalar_cutoff S product t|)%:E,(majorant t)%:E; split.
  - exists (total_scalar_cutoff S product t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin /majorant.
  case: (pselect (S t))=> at_t; last by rewrite !(total_scalar_cutoff_off _ at_t) normr0 mulr0.
  have t0 := lt_trans a0 (at_t : a < t).
  by rewrite !(total_scalar_cutoff_on _ at_t) (ger0_norm (mulr_ge0 (F0 t) (G0 t t0))); exact: product_bound.
have [v int_v] := (@measure_dominated_summable R R L LM _ _ measured_product sum_majorant dominates).1.
exists v; apply: (measure_integral_graph_equivalent _ int_v)=> t z.
exact: iff_sym (total_scalar_cutoff_integrand_graph S product t z).
Qed.

End OrderOneConvolutionTailFinite.
