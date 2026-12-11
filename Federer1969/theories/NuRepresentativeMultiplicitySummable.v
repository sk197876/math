(** Federer (1969), 4.2.26, p. 430. A linearly bounded change
    of the integer coefficients preserves summability. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground BorelFunctionBasic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP
  PartialFunctionUP PartialFunctionBasic PartialAbsolutePartsGraph
  PartialExtendedOrderLoci MeasurableFunctionUP MeasurableTotalBasic
  MeasurableRealEmbedding MeasureLpNorm ExtendedRealOrderTopology
  NormMetric NormMetricContinuity RealNormUP SummableRealFunctionUP
  SummableRealArithmetic MeasureAbsoluteSummability
  MeasurableGraphEquivalence VectorDaniellHypotheses VectorDaniellRationalSpan
  SeparableVectorLone
  NuRepresentativeMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_multiplicity_vector_summable]: the new
    multiplicity norm has a finite integral and the field is L^1
    after the reduction of Federer 4.2.26, p. 430. *)
Lemma nu_multiplicity_vector_summable (R : realType) (X : choiceType)
    (V : lmodType R) (N : V -> R) (hN : is_real_norm N)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (g : X -> real_norm_metric_space hN) (a : nat -> int) (c : R) :
  is_separable_normed_space hN ->
  is_measure_lp_function mu 1%R (partial_function_total g) ->
  0 <= c -> (forall q, `|((a q)%:~R : R)| <= c * q%:R) ->
  let w := fun x => (@nu_multiplicity_vector R a V N (g x)
    : real_norm_metric_space hN) in
  is_measure_lp_function mu 1%R (partial_function_total w) /\
  summable_real_functions mu (fun x => N (w x)).
Proof.
move=> hSep hg hc hA w.
have hMeas := @nu_multiplicity_vector_measurable R a V N hN
  X mu hm g hSep hg.2.1.1.
have hReal : is_measure_measurable_function mu
    (partial_function_total (fun x => (N (w x) : real_line_metric R))).
  exact: (@measurable_total_borel_postcomposition R X
    (real_norm_metric_space hN) (real_line_metric R) mu hm w _ hMeas
    (continuous_borel_function (@real_norm_metric_norm_continuous R V N hN))).
have hExtended := @measurable_total_real_embedding R X mu hm _ hReal.
have hIntegrand : is_measure_measurable_function mu
    (real_total_integrand (fun x => N (w x))).
  apply: (@measurable_function_graph_equivalent R X _ mu _ _ _ hExtended).
  move=> x z; symmetry; exact: real_total_integrand_graph.
have hOriginal := @total_vector_norm_integral R X V N hN mu hm g hg.2.1.1.
have hFinite := hg.2.2.1.
have hNonneg : (0 <= measure_lp_norm mu N 1%R (partial_function_total g))%E.
  exact: (@measure_lp_norm_nonnegative R X V N hN mu 1%R
    (partial_function_total g) hm hg.1 hg.2.1.1).
have hFin : measure_lp_norm mu N 1%R (partial_function_total g) \is a fin_num.
  by rewrite (ge0_fin_numE hNonneg).
have hSum : summable_real_functions mu (fun x => N (g x)).
  exists (fine (measure_lp_norm mu N 1%R (partial_function_total g))).
  by rewrite fineK.
have hMajorant := @summable_real_scale R X mu hm _ c hSum.
have hDom : measure_almost_everywhere mu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value
        (real_total_integrand (fun x => N (w x))))
      (real_total_integrand (fun x => c * N (g x)))).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  exists (N (w x))%:E, (c * N (g x))%:E; split.
  - exists (N (w x))%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin (ger0_norm (real_seminorm_nonnegative hN.1 (w x))).
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; exact: (@nu_multiplicity_vector_bound R a V N hN
    (g x) c hc hA).
have hOut := (@measure_dominated_summable R X mu hm _ _
  hIntegrand hMajorant hDom).1.
split; last exact hOut.
have [b hb] := hOut.
have [D hD] := rational_dense_subspace_exists hSep.
exact: (@separable_vector_summable_norm_lone R X V N hN D hD mu hm w b
  hMeas hb).
Qed.
