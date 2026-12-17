(** Federer (1969), 4.5.9(23), p. 484, and (30), p. 486.
    In dimension one the absolutely continuous
    representative and summable derivative give the
    finite height power required on p. 511. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric SmoothCompactSet
  RealMetricBackground LocallyAbsolutelyContinuousCurve RealDerivativeRepresentative
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanOneCoordinate
  ScalarEuclideanApproximateLimits LebesgueScalarMeasure
  TotalScalarLpUP MeasureUP MeasureBasic MeasureAlmostUP MeasureIntegralUP
  MeasurableFunctionUP SummableRealFunctionUP TopologicalBorel
  SubgraphMorreyScalarACL SubgraphMorreyBoundedPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_one_dimensional_lp]:
    the one-dimensional alternatives in Federer
    4.5.9(23), p. 484, and (30), p. 486. Their use
    in the supercritical estimate of 4.5.15, p. 511,
    gives the finite Lp hypothesis for the height.
    The scalar identification is the first-factor
    measure law of 2.6.5, pp. 119–120. *)
Lemma subgraph_morrey_one_dimensional_lp (R : realType)
    (f : R_n R 1 -> R) (u g : R -> R)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R 1)) setT)
    (c M p : R) :
  1 <= p ->
  is_measure_measurable_function (@euclidean_lebesgue_measure R 1) (total_scalar_function f) ->
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  (forall t, c < t -> f (euclidean_one_embed t) = 0) ->
  is_locally_absolutely_continuous_curve (u : R -> real_line_metric R) ->
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set t : real_line_metric R | f (euclidean_one_embed t) = u t] ->
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set t : real_line_metric R | real_derivative_representative u t = g t] ->
  0 <= M ->
  is_measure_integral (@lebesgue_scalar_measure R)
    (real_total_integrand (fun t : real_line_metric R => `|g t|)) M%:E ->
  total_scalar_lp (@euclidean_lebesgue_measure R 1) p%:E f.
Proof.
move=> hp hf hOff hRight hAC hFc hDer hM0 hM.
pose XI := inner_metric_space (@euclidean_inner_productP R 1).
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 1)).
pose Leb := @euclidean_lebesgue_measure R 1.
have hm := @euclidean_lebesgue_is_measure R 1.
have hKc := smooth_compact_is_compact K.
have hKFinite := @euclidean_distribution_measure_compact_finite R 1 _ hKc.
have hK := @euclidean_distribution_measure_borel R 1 _
  (closed_borel_set (compact_closed (@metric_hausdorff R XT) hKc)).
have hFin : (Leb (smooth_compact_carrier K) \is a fin_num)%E.
  by rewrite (ge0_fin_numE (measure_nonnegative hm _)).
have hV := esym (fineK hFin).
have h := @subgraph_morrey_scalar_acl_essential_bound R u g hAC hDer M hM
  (fun t => f (euclidean_one_embed t)) c hFc hRight.
have hAe : measure_almost_everywhere Leb [set x : XI | `|f x| <= M].
  change ((@euclidean_lebesgue_measure R 1) (~` [set x : XI | `|f x| <= M]) = 0%E).
  rewrite (@euclidean_one_embed_measure_preimage R (~` [set x : XI | `|f x| <= M])).
  exact h.
exact: (@subgraph_morrey_supported_bounded_lp R XI Leb hm p f _ _ M
  hp hf hK hV hOff hM0 hAe).
Qed.
