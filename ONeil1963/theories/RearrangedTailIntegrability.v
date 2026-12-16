(** O'Neil (1963), Corollary 1.6, p. 134.
    The three tail integrands are summable whenever the product
    of the two decreasing averages is summable on the same tail. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import RealMetricBackground RealNormUP NormMetric ExtendedRealOrderTopology MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureAbsoluteSummability LebesgueScalarMeasure
  CovariantMeasureOpenMeasurability BorelRegularMeasureUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableRealEmbedding MeasurableTotalCutoff PartialFunctionUP PartialFunctionBasic
  TotalScalarLpUP TotalScalarMeasurability TotalScalarArithmetic TotalScalarCutoff ExtendedLatticeDensity
  SummableRealFunctionUP PartialAbsolutePartsGraph PartialExtendedOrderLoci.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity
  RearrangedPositiveDensityLaws RearrangedPrimitive RearrangedAverageMeasurable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedTailIntegrability.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R) (a : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation A := (@oneil_1_2_rearranged_average R X mu f).
Local Notation B := (@oneil_1_2_rearranged_average R Y nu g).
Local Notation F t := (fine (A t)).
Local Notation G t := (fine (B t)).
Local Notation Fa t := (F (Num.max a t)).
Local Notation Ga t := (G (Num.max a t)).
Local Notation Df := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation Dg := (@oneil_1_5_positive_rearranged_density R Y nu g).
Local Notation fstar t := (fine (Df t)).
Local Notation gstar t := (fine (Dg t)).
Local Notation S := [set t : R | a < t].
Local Notation tail h := (total_scalar_cutoff S h).
Local Notation summable h := (is_measure_summable L (real_total_integrand (tail h))).
Local Notation scalar := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation Measured h := (@is_measure_measurable_function R R [the topologicalType of scalar] L (total_scalar_function h)).

Theorem oneil_1_6_summable_rearranged_tail_products :
  is_measure mu -> is_measure nu ->
  (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  (forall v, measure_measurable nu [set y | v < `|g y|]) ->
  0 < a -> (A a < +oo)%E -> (B a < +oo)%E ->
  summable (fun t => F t*G t) ->
  summable (fun t => fstar t*gstar t) /\ summable (fun t => F t*gstar t) /\ summable (fun t => (F t-fstar t)*G t).
Proof.
move=> measure_mu measure_nu levels_f levels_g a0 finite_A finite_B product.
have [f_finite f_density] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels_f a0 finite_A.
have [g_finite g_density] := @oneil_1_2_finite_average_and_density R Y nu g a measure_nu levels_g a0 finite_B.
have measured_F := @oneil_1_6_rearranged_average_from_positive_endpoint R X mu f a measure_mu levels_f a0 finite_A.
have measured_G := @oneil_1_6_rearranged_average_from_positive_endpoint R Y nu g a measure_nu levels_g a0 finite_B.
have measured_f := @fine_density_measurable R R L LM Df
  (@oneil_1_5_positive_rearranged_density_measurable R X mu f measure_mu levels_f).
have measured_g := @fine_density_measurable R R L LM Dg
  (@oneil_1_5_positive_rearranged_density_measurable R Y nu g measure_nu levels_g).
have difference : Measured (fun t => Fa t-fstar t).
  apply: (@total_scalar_continuous_binary_operation R R L LM (fun t => Fa t) (fun t => fstar t)
    (fun p : real_line_metric R * real_line_metric R => p.1-p.2) _ measured_F measured_f).
  change (continuous (fun p : R^o * R^o => p.1-p.2)).
  by move=> p; apply: cvgB; [exact: cvg_fst|exact: cvg_snd].
have measured_S : measure_measurable L S.
  apply: (@borel_regular_open_measurable R (real_line_metric R) L (lebesgue_scalar_borel_regular R)).
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun t => t) a).
  by move=> t; exact: cvg_id.
have f_bounds t (t0 : 0 < t) : 0 <= fstar t <= F t.
  have compare := @oneil_1_2_rearrangement_below_average R X mu f t t0.
  have eq : Df t = @oneil_1_2_rearrangement R X mu f t by rewrite /oneil_1_5_positive_rearranged_density t0.
  apply/andP; split.
  - by apply: fine_ge0; rewrite eq; exact: oneil_1_2_rearrangement_nonnegative.
  by rewrite -eq -(fineK (f_density t)) -(fineK (f_finite t t0)) lee_fin in compare.
have g_bounds t (t0 : 0 < t) : 0 <= gstar t <= G t.
  have compare := @oneil_1_2_rearrangement_below_average R Y nu g t t0.
  have eq : Dg t = @oneil_1_2_rearrangement R Y nu g t by rewrite /oneil_1_5_positive_rearranged_density t0.
  apply/andP; split.
  - by apply: fine_ge0; rewrite eq; exact: oneil_1_2_rearrangement_nonnegative.
  by rewrite -eq -(fineK (g_density t)) -(fineK (g_finite t t0)) lee_fin in compare.
have tail_summable (h v : R -> R) : Measured v -> (forall t, S t -> v t=h t) ->
    (forall t, S t -> 0 <= h t <= F t*G t) -> summable h.
  move=> measured_v agreement ordered.
  have raw := @measurable_total_cutoff R R [the topologicalType of scalar] L LM S v 0 measured_S measured_v.
  have measured_h : Measured (tail h).
    apply: (@measurable_function_graph_equivalent R R _ L _ _ _ raw)=> t u.
    change ((if pselect (S t) then v t else 0)=u <-> tail h t=u).
    case: (pselect (S t))=> at_t.
    - by rewrite (total_scalar_cutoff_on h at_t) agreement.
    by rewrite (total_scalar_cutoff_off h at_t).
  have measured : is_measure_measurable_function L (real_total_integrand (tail h)).
    have embedded := @measurable_total_real_embedding R R L LM (tail h) (total_scalar_real_measurable LM measured_h).
    apply: (@measurable_function_graph_equivalent R R _ L _ _ _ embedded)=> t z.
    change ((tail h t)%:E = z <-> partial_function_graph (real_total_integrand (tail h)) t z).
    by rewrite real_total_integrand_graph.
  have bound : measure_almost_everywhere L (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (tail h)))
      (real_total_integrand (tail (fun u => F u*G u)))).
    apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
    exists (`|tail h t|)%:E, (tail (fun u => F u*G u) t)%:E; split.
    - exists (tail h t)%:E; split; first by apply/real_total_integrand_graph.
      by rewrite abse_EFin.
    split; first by apply/real_total_integrand_graph.
    rewrite lee_fin; case: (pselect (S t))=> at_t.
    - by rewrite !(total_scalar_cutoff_on _ at_t) (ger0_norm (andP (ordered t at_t)).1); exact: (andP (ordered t at_t)).2.
    by rewrite !(total_scalar_cutoff_off _ at_t) normr0.
  exact (@measure_dominated_summable R R L LM _ _ measured product bound).1.
split.
  apply: (tail_summable (fun t => fstar t*gstar t) (fun t => fstar t*gstar t)
    (measurable_total_scalar_product LM measured_f measured_g) (fun _ _ => erefl)).
  move=> t at_t; have t0 := lt_trans a0 at_t.
  have [f0 f_le] := andP (f_bounds t t0); have [g0 g_le] := andP (g_bounds t t0).
  by apply/andP; split; [exact: mulr_ge0 f0 g0|exact: ler_pM f0 g0 f_le g_le].
split.
  apply: (tail_summable (fun t => F t*gstar t) (fun t => Fa t*gstar t)
    (measurable_total_scalar_product LM measured_F measured_g)).
  - by move=> t at_t; rewrite (max_idPr (ltW at_t)).
  move=> t at_t; have t0 := lt_trans a0 at_t.
  have [f0 f_le] := andP (f_bounds t t0); have [g0 g_le] := andP (g_bounds t t0).
  have F0 := le_trans f0 f_le.
  apply/andP; split; first exact: mulr_ge0 F0 g0.
  exact (@ler_wpM2l R (F t) F0 _ _ g_le).
apply: (tail_summable (fun t => (F t-fstar t)*G t) (fun t => (Fa t-fstar t)*Ga t)
  (measurable_total_scalar_product LM difference measured_G)).
- by move=> t at_t; rewrite (max_idPr (ltW at_t)).
move=> t at_t; have t0 := lt_trans a0 at_t.
have [f0 f_le] := andP (f_bounds t t0); have [g0 g_le] := andP (g_bounds t t0).
have G0 := le_trans g0 g_le.
apply/andP; split; first by apply: mulr_ge0 G0; rewrite subr_ge0.
apply: (@ler_wpM2r R (G t) G0); by rewrite lerBlDr lerDl.
Qed.

End RearrangedTailIntegrability.
