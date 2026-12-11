(** Federer (1969), 4.5.9, p. 488. The approximate upper limit of a
    Lebesgue measurable real-valued function agrees with the function
    almost everywhere by 2.9.13. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground RealLineSeparability
  ExtendedRealOrderTopology CountableOrderIntervals EuclideanLebesgueDimensions
  EuclideanApproximateContext CenteredBallRelations
  EuclideanApproximateRealOrder MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP MeasurableOrderRays
  MeasurableRealPairs MeasureApproximateLimitUP MeasurableApproximateContinuity
  PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages SummableRealFunctionUP
  SlicePropertiesFlatSummable SubgraphCurrentHead.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope order_scope.

Section SubgraphApproximateHeight.
Variable R : realType.
Variable n : nat.
Variable f : R_n R n -> R.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation F := (partial_function_total (f : Z -> real_line_metric R)).

(** Source for [subgraph_measurable_real_function]: the measurable
    real-valued function in Federer 4.5.9, p. 482, as required by 2.9.13
    on p. 488. The rational rays of 2.3.2(2), p. 73, give the supporting
    transfer from its total extended-real integrand. *)
Lemma subgraph_measurable_real_function :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  is_measure_measurable_function Leb F.
Proof.
move=> hf.
have hDom : measure_almost_everywhere Leb (partial_function_domain F).
  rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hm.
apply: (@measurable_order_dense_rays_iff R [the choiceType of Z] _
  [the orderTopologicalType _ of R^o] [the countType of (rat : Type)]
  Leb hm F (fun q => ratr q) (@real_rationals_order_dense R) hDom).2 => q.
have hRay : measure_measurable Leb (partial_function_preimage
    (real_total_integrand f) [set y : extended_real_line R | y < (ratr q)%:E]).
  exact: (measurable_function_open_preimage hf
    (@order_strict_lower_ray_open _
      [the orderTopologicalType _ of order_topology (\bar R)] (ratr q)%:E)).
have eRay : partial_function_preimage F [set y | y < ratr q] =
    partial_function_preimage (real_total_integrand f)
      [set y : extended_real_line R | y < (ratr q)%:E].
  rewrite partial_function_total_preimage.
  apply/seteqP; split=> x /=.
  - move=> hx; exists (f x)%:E; split; first exact/real_total_integrand_graph.
    change (is_true ((f x)%:E < (ratr q : R)%:E)%E).
    by rewrite lte_fin.
  - move=> [a [/real_total_integrand_graph <- ha]].
    change (is_true ((f x)%:E < (ratr q : R)%:E)%E) in ha.
    by move: ha; rewrite lte_fin.
by rewrite eRay.
Qed.

(** Source for [subgraph_approximate_upper_almost_equal]: Federer
    4.5.9, p. 488, where mu(x) = f(x) for L^n almost every x by 2.9.13,
    p. 159. The finite approximate limit identifies mu by the
    approximate order limits of 2.9.12. Direct formalisation. *)
Theorem subgraph_approximate_upper_almost_equal :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  measure_almost_everywhere Leb [set x | subgraph_current_upper f x = (f x)%:E].
Proof.
move/subgraph_measurable_real_function => hf.
have hDom : measure_almost_everywhere Leb (partial_function_domain F).
  rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hm.
have [D [hCount hDense]] := real_line_countable_dense R.
have hApprox := (@federer_2_9_13 R [the metricType R of Z]
  [the metricType R of real_line_metric R] Leb V D F
  (euclidean_approximate_context R n) hCount hDense hDom).1 hf.
apply: (@measure_almost_everywhere_mono R [the choiceType of Z]
  Leb hm _ _ _ hApprox) => x [a [ha hLim]].
have hfx : f x = a := ha.
rewrite -hfx in hLim.
have [hUpper _] := (euclidean_approximate_real_order_iff F x (f x)).1 hLim.
by rewrite /subgraph_current_upper /subgraph_current_function
  -slice_total_postcompose.
Qed.

End SubgraphApproximateHeight.
