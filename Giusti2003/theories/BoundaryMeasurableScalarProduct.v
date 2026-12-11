(** Giusti (2003), section 8.5, p. 284, and Proposition 10.1,
    p. 351. Multiplication by a scalar cutoff preserves
    measurability for the actual norm of the field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric NormMetricScaleContinuity InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness MeasureUP PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic
  BorelFunctionBasic MeasurableBoundedBilinearProduct EllipticL2
  MeasurableNormedFunctionUP MeasurableTotalNormedArithmetic SeparableTargetNormedMeasurability
  MeasureRestriction PartialZeroExtension RestrictedFunctionMeasurability MeasurableGraphEquivalence
  TotalScalarLpUP VectorDaniellHypotheses LocalUniquenessExample WhitneyExtensionFunction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMeasurableScalarProduct.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation G := (inner_norm_real_norm hDot).
Local Notation E := (inner_metric_space hDot).
Local Notation T := (real_norm_metric_space G).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hSep : is_separable_normed_space G.
Local Notation M f := (@is_measure_measurable_function R X [the topologicalType of E]
  mu (partial_function_total (f : X -> E))).

Theorem giusti_10_1_measurable_scalar_product (a : X -> R^o) (f : X -> V) :
  @is_measure_measurable_function R X [the topologicalType of S] mu (total_scalar_function a) ->
  M f -> M (fun x => a x*:f x).
Proof.
move=> ha hf.
have h := @measurable_bounded_bilinear_product R X R^o V V
  (fun t : R^o => `|t|) (inner_norm hDot) (inner_norm hDot) GS G G mu hm
  (fun t w => t*:w) (@scalar_vector_bounded_bilinear R V (inner_norm hDot) G) a f
  (@scalar_norm_separable R) hSep ha (elliptic_inner_norm_measurable hm hf).
have hId : continuous (fun p : T => (p : E)).
  apply: (@metric_fixed_lipschitz_continuous R T E _ 1 ler01)=> p q.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
exact: (@measurable_total_borel_postcomposition R X T E mu hm _ _ h (continuous_borel_function hId)).
Qed.
Theorem giusti_10_1_measurable_field_sum (f g : X -> V) :
  M f -> M g -> M (fun x => f x+g x).
Proof.
move=> hf hg.
have [D [hD hDense]] := hSep.
have hNorm (v : X -> E) (hv : M v) :=
  @separable_target_measurable_normed R X V (inner_norm hDot) G D mu hm (partial_function_total (v : X -> T)) hD hDense
    (elliptic_inner_norm_measurable hm hv).
have h := @measurable_normed_total_add R X V (inner_norm hDot) G mu hm f g (hNorm f hf) (hNorm g hg).
have hId : continuous (fun p : T => (p : E)).
  apply: (@metric_fixed_lipschitz_continuous R T E _ 1 ler01)=> p q.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
exact: (@measurable_total_borel_postcomposition R X T E mu hm _ _ h.1 (continuous_borel_function hId)).
Qed.

Theorem giusti_10_3_supported_field_measurable (K : set X) (f : X -> V) :
  measure_measurable mu K ->
  @is_measure_measurable_function R X [the topologicalType of E]
    (measure_restrict mu K) (partial_function_total (f : X -> E)) ->
  (forall x, ~ K x -> f x = 0) -> M f.
Proof.
move=> hK hf hOff.
have hMeas := @restricted_measurable_zero_extension R X E mu hm 0 K (partial_function_total (f : X -> E)) hK hf.
apply: (@measurable_function_graph_equivalent R X E mu _ _ _ hMeas)=> x z.
rewrite partial_function_zero_extension_graph.
change ((K x /\ f x = z) \/ (~ K x /\ z = 0) <-> f x = z).
case: (pselect (K x))=> hx; first tauto.
have hz := @hOff x hx.
by rewrite hz; split; [move=> [[h _]|[_ ->]] | move=> <-; right]; tauto.
Qed.
End BoundaryMeasurableScalarProduct.
