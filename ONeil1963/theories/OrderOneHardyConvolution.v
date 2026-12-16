(** O'Neil (1963), proof of Theorem 2.6, p. 138.
    For principal output exponent two, apply Hardy's inequality
    to the reciprocal of the positive tail in Corollary 1.6. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval normed_module ring.
From Federer Require Import RealMetricBackground RealNormUP NormMetric ExtendedRealOrderTopology
  RealPower MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralBounds MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral RealTotalCharacteristicBounds
  MeasureSubsetIntegral PartialZeroExtension MeasurableFunctionUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarCutoff DisjointScalarCutoffSeries LebesgueScalarMeasure EuclideanLebesgueBoxes
  BorelRegularMeasureUP CovariantMeasureOpenMeasurability.
From ONeil1963 Require Import PositiveReciprocalTail PositiveProfileMeasurability
  OrderOneWeightedInput OrderOneWeightedOutput.
From Zygmund1959 Require Import WeightedHardyMeasurability WeightedHardyPrimitiveMeasurable WeightedHardyInequality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderOneHardyConvolution.
Variables (R : realType) (p alpha K : R) (F G H : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation C f t :=
  ((f : real_line_metric R -> real_line_metric R) @ (t : real_line_metric R) --> f t).
Local Notation tail t := [set u : R | t < u].
Local Notation product := (fun t => F t*G t).
Local Notation inverse := (fun t => product t^-1 * (t^-1)^+2).
Local Notation psi := (fun t => (t^-1)^+2 * product t^-1).
Local Notation cut := (total_scalar_cutoff P).
Local Notation power f r := (fun t => real_power (f t) r).
Local Notation weighted f k := (fun t => real_power t k * real_power (f t) p).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (@is_measure_measurable_function R R [the topologicalType of scalar] L
  (total_scalar_function f)).
Local Notation int f := (real_total_integrand f).

Theorem oneil_2_6_fractional_convolution_hardy_bound (A : R) :
  1 < p -> p^-1 = 1/2+alpha -> 0 <= K ->
  (forall t, 0 < t -> 0 <= F t) -> (forall t, 0 < t -> 0 <= G t) ->
  (forall t, 0 < t -> 0 <= H t) ->
  (forall t, 0 < t -> C F t) -> (forall t, 0 < t -> C G t) -> (forall t, 0 < t -> C H t) ->
  (forall t, 0 < t -> G t <= K*real_power t (alpha-1)) ->
  is_measure_integral L (int (cut (power F p))) A%:E ->
  (forall t, 0 < t -> exists w : R,
    is_measure_subset_integral L (tail t) (int product) w%:E /\ H t <= w) ->
  exists v : R, is_measure_integral L (int (cut (weighted H (p/2-1)))) v%:E /\
    0 <= v /\ v <= real_power 2 p*(real_power K p*A).
Proof.
move=> p1 exponent K0 F0 G0 H0 F_cont G_cont H_cont kernel energy tail_bound.
have p0 := lt_trans ltr01 p1.
have product0 t (t0 : 0 < t) : 0 <= product t := mulr_ge0 (F0 t t0) (G0 t t0).
have product_cont t (t0 : 0 < t) : C product t.
  exact: (cvgM (F_cont t t0) (G_cont t t0)).
have inverse_cont t (t0 : 0 < t) : C inverse t.
  have reciprocal := @oneil_2_6_positive_profile_reciprocal_continuous R product product_cont t t0.
  have inv_id := @inv_continuous R t (ltac:(by rewrite (gt_eqF t0))).
  rewrite !expr2.
  exact: (cvgM reciprocal (cvgM inv_id inv_id)).
have same_inverse : inverse = psi by apply: funext=> t; rewrite mulrC.
have psi_cont t (t0 : 0 < t) : C psi t.
  have reciprocal := @oneil_2_6_positive_profile_reciprocal_continuous R product product_cont t t0.
  have inv_id := @inv_continuous R t (ltac:(by rewrite (gt_eqF t0))).
  rewrite !expr2.
  exact: (cvgM (cvgM inv_id inv_id) reciprocal).
have psi0 t (t0 : 0 < t) : 0 <= psi t.
  have inv_pos : 0 < t^-1 by rewrite invr_gt0.
  exact: (mulr_ge0 (sqr_ge0 (t^-1)) (product0 t^-1 inv_pos)).
have measured_P : measure_measurable L P.
  apply: (@borel_regular_open_measurable R (real_line_metric R) L (lebesgue_scalar_borel_regular R)).
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun u => u) 0).
  by move=> u; exact: cvg_id.
have input_measured f k (f0 : forall t, 0 < t -> 0 <= f t) (f_cont : forall t, 0 < t -> C f t) :
    is_measure_measurable_function L (int (cut (weighted f k))).
  refine (@oneil_2_6_positive_profile_measurable_integrand R P (weighted f k) measured_P (fun t Ht => Ht) _).
  exact (@oneil_2_6_positive_profile_weighted_power_measurable R f k p p0 f0 f_cont).
pose s := (p/2-1 : R).
pose k := (3 * p / 2 - 1 : R).
have [u [weighted_input [u0 input_bound]]] := @oneil_2_6_fractional_hardy_input R p alpha K F G A
  p0 exponent K0 F0 G0 kernel energy (@input_measured product k product0 product_cont)
  (@input_measured psi s psi0 psi_cont).
have s_lt : p/2-1 < p-1.
  rewrite ltrD2r ltr_pdivrMr ?ltr0n //.
  by rewrite mulr_natr mulr2n ltrDl.
have full_measured : M (cut psi) := @zygmund_I_9_16_positive_cutoff_measurable R psi psi_cont.
have cut_psi0 t : 0 <= cut psi t.
  case: (pselect (P t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
  by rewrite (total_scalar_cutoff_on _ at_t); exact: psi0.
have source_eq : cut (weighted (cut psi) (p/2-1)) = cut (weighted psi (p/2-1)).
  apply: funext=> t; case: (pselect (P t))=> at_t.
  - by rewrite !(total_scalar_cutoff_on _ at_t).
  by rewrite !(total_scalar_cutoff_off _ at_t).
have [J [origin [prefix [B [hardy [B0 B_bound]]]]]] := @zygmund_I_9_16_weighted_hardy R p s
  (cut psi) u p1 s_lt cut_psi0 full_measured (ltac:(by rewrite source_eq)).
have prefix_psi t (t0 : 0 < t) : is_measure_subset_integral L (`]0,t]%classic) (int psi) (J t)%:E.
  apply: (measure_integral_graph_equivalent _ (prefix t t0))=> x z.
  case: (pselect ((`]0,t]%classic : set R) x))=> at_x.
  - have pos : P x by move: at_x; rewrite set_itvoc=> /andP[].
    by rewrite !partial_function_zero_extension_on // !real_total_integrand_graph (total_scalar_cutoff_on _ pos).
  by rewrite !partial_function_zero_extension_off.
have J0 t (t0 : 0 < t) : 0 <= J t.
  pose interval := (`]0,t]%classic : set R).
  have integral := prefix t t0.
  have hlo := @measure_lower_integral_nonnegative R R L LM _
    (@real_total_nonnegative_almost R R L LM _ (nonnegative_scalar_cutoff interval cut_psi0)).
  have integral_cut : is_measure_integral L (int (total_scalar_cutoff interval (cut psi))) (J t)%:E.
    apply: (measure_integral_graph_equivalent _ integral)=> x z.
    exact: (total_scalar_cutoff_integrand_graph interval (cut psi) x z).
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) integral_cut.2.2) lee_fin in hlo.
have domination t (t0 : 0 < t) : 0 <= H t <= J t^-1.
  have [w [int_tail H_w]] := tail_bound t t0.
  have tail_measurable : measure_measurable L (tail t).
    apply: (@borel_regular_open_measurable R (real_line_metric R) L (lebesgue_scalar_borel_regular R)).
    apply: (@real_strict_upper_level_open R (real_line_metric R) (fun u => u) t).
    by move=> x; exact: cvg_id.
  have measured_tail := @oneil_2_6_positive_profile_measurable_integrand R (tail t) product tail_measurable
    (fun s ts => lt_trans t0 ts) (@zygmund_I_9_16_positive_cutoff_measurable R product product_cont).
  have measured_inverse := @oneil_2_6_positive_profile_measurable_integrand R (`]0,t^-1[%classic) inverse
    (lebesgue_scalar_open_interval_measurable _ _) (fun s => ltac:(by rewrite set_itvoo=> /andP[]))
    (@zygmund_I_9_16_positive_cutoff_measurable R inverse inverse_cont).
  have int_prefix := (@oneil_2_6_positive_reciprocal_tail_prefix R product t w%:E t0 product0
    measured_tail measured_inverse).1 int_tail.
  rewrite same_inverse in int_prefix.
  have inv_pos : 0 < t^-1 by rewrite invr_gt0.
  have equal := EFin_inj (measure_integral_unique int_prefix (prefix_psi t^-1 inv_pos)).
  by rewrite -equal H0.
have J_cont := @zygmund_I_9_16_positive_primitive_continuous R (cut psi) J origin prefix.
have reciprocal_cont := @oneil_2_6_positive_profile_reciprocal_continuous R J J_cont.
have hardy_exponent : s-p = -p/2-1 by rewrite /s; field; rewrite ?pnatr_eq0.
rewrite hardy_exponent in hardy.
have hardy_integral : is_measure_integral L (int (cut (weighted J (-p/2-1)))) B%:E.
  apply: (measure_integral_graph_equivalent _ hardy)=> t z.
  exact: (total_scalar_cutoff_integrand_graph P (weighted J (-p/2-1)) t z).
have inverse_J0 t (t0 : 0 < t) : 0 <= J t^-1.
  apply: (J0 t^-1).
  by rewrite invr_gt0.
have [v [integral /andP[v0 v_B]]] := @oneil_2_6_fractional_hardy_output R p J H B p0 domination hardy_integral
  (@input_measured (fun t => J t^-1) s inverse_J0 reciprocal_cont)
  (@input_measured H s H0 H_cont).
have coefficient : p/(p-1-(p/2-1)) = 2.
  have denominator : p-1-(p/2-1)=p/2 by field; rewrite ?pnatr_eq0.
  by rewrite denominator; field; rewrite ?(gt_eqF p0) ?pnatr_eq0.
rewrite /s coefficient in B_bound.
exists v; split=> //; split=> //.
exact: (le_trans v_B (le_trans B_bound (@ler_wpM2l R (real_power 2 p) (real_power_nonnegative _ _) _ _ input_bound))).
Qed.

End OrderOneHardyConvolution.
