(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): apply
    the earlier scalar differentiation theorem
    to the actual variation density.
    This adapter keeps the original partial
    density-measure quotient instead of replacing
    undefined means by assigned values. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureDensityUP MeasureDensity MeasureMeanFunction MeasureDerivationContext
  MeasureDerivates CoveringRelationUP CoveringRelationLimits CoveringFamilyUP
  BorelRegularMeasureUP CoveringLimitGraphEquivalence NonnegativeMeasureDifferentiation
  SummableRealFunctionUP SummableSubsetRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [nonnegative_density_original_derivate]:
    the use of 2.9.8, p. 156,
    in 4.1.28, p. 386. Its
    integral means have exactly the original
    density-measure ratio graph on every
    covering cell. No global bound on
    the scalar density is imposed. *)
Theorem nonnegative_density_original_derivate (R : realType)
    (X : metricType R) (mu : set X -> \bar R) (V : X -> set X -> Prop)
    (f : partial_function X (extended_real_line R)) :
  is_measure_derivation_context mu V ->
  is_measure_measurable_function mu f ->
  measure_almost_everywhere mu (partial_extended_nonnegative_locus f) ->
  (forall A, metric_set_bounded A -> measure_measurable mu A ->
    exists c : R, is_measure_subset_integral mu A f c%:E) ->
  measure_almost_equal mu (measure_derivate (measure_with_density mu f) mu V) f.
Proof.
move=> hContext hF hPositive hLocal.
have hMu := derivation_context_measure hContext.
have hBase := derivation_measure_law hMu.
have hMeans := nonnegative_measure_differentiation hContext hF hPositive hLocal.
pose nu := measure_with_density mu f.
have hGraph x S : V x S -> forall y,
    partial_function_graph (measure_mean_function mu f) S y <->
    partial_function_graph (measure_ratio_function nu mu) S y.
  move=> hS y.
  have hBorel := @vitali_relation_borel R X mu V (derivation_context_vitali hContext)
    S (ex_intro _ x (conj Logic.I hS)).
  have hMeasurable := @borel_regular_borel_measurable R X mu hBase
    (derivation_measure_borel_regular hMu) S hBorel.
  exact: @nonnegative_mean_density_graph R X mu nu f S y hBase
    (measure_with_density_laws mu f) hF hPositive hMeasurable.
have hLimits := @covering_limit_graph_equivalent R X V
  (measure_mean_function mu f) (measure_ratio_function nu mu) hGraph.
apply: (@measure_almost_everywhere_mono R X mu hBase _ _ _ hMeans)
  => x [y [hMean hValue]].
exists y; split; last exact hValue.
exact: (hLimits x y).1 hMean.
Qed.

(** Source for [summable_nonnegative_density_original_derivate]:
    the scalar norm of the L1
    multivector field in 4.1.28(4),
    p. 386, is summable. This
    supplies all finite local integrals
    needed by the earlier theorem;
    the original norm may be unbounded. *)
Theorem summable_nonnegative_density_original_derivate (R : realType)
    (X : metricType R) (mu : set X -> \bar R) (V : X -> set X -> Prop)
    (k : X -> R) :
  is_measure_derivation_context mu V ->
  summable_real_functions mu k -> (forall x, (0 <= k x)%R) ->
  measure_almost_everywhere mu [set x | partial_function_graph
    (measure_derivate (measure_with_density mu (real_total_integrand k)) mu V)
    x (k x)%:E].
Proof.
move=> hContext hSummable hK.
have hMu := derivation_measure_law (derivation_context_measure hContext).
have [c hIntegral] := hSummable.
have hF := hIntegral.1.
have hPositive : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand k)).
  apply: (@measure_almost_everywhere_mono R X mu hMu setT _ _
    (measure_almost_everywhere_true hMu)) => x _.
  exists (k x)%:E; split.
  - exact: (real_total_integrand_graph k x _).2 (erefl _).
  - by rewrite lee_fin; exact: hK.
have hLocal A : metric_set_bounded A -> measure_measurable mu A ->
    exists b : R, is_measure_subset_integral mu A (real_total_integrand k) b%:E.
  move=> _ hA.
  exact: @summable_measurable_zero_extension R X mu hMu A
    (real_total_integrand k) hA hSummable.
have hAgreement := nonnegative_density_original_derivate hContext hF hPositive hLocal.
apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _ hAgreement)
  => x [y [hDerivate hValue]].
have hValueEq := (real_total_integrand_graph k x y).1 hValue.
by rewrite -hValueEq in hDerivate.
Qed.
