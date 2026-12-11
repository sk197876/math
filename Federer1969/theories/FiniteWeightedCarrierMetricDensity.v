(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): the
    variation density equals the original
    multivector length. This supporting finite
    Euclidean statement applies 2.9.8 to
    an arbitrary nonnegative L1 weight
    on the density-one carrier. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  InnerNorm HilbertFormCompactness EuclideanInnerProduct PartialFunctionUP
  PartialExtendedOrderLoci MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP SummableRealFunctionUP MeasureDensityUP MeasureDensity
  BorelRegularMeasureUP MeasureDerivationContext MetricDensities
  FiniteEuclideanNormDerivationContext NonnegativeDensityOriginalDerivate
  RelativeDerivateMetricDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [finite_weighted_carrier_metric_density]:
    the actual density equation obtained
    from 3.2.19 and 2.9.8 in
    4.1.28, p. 386. Every finite
    nonnegative multiplicity is allowed; its
    function need not be bounded.
    Dimension zero is included. *)
Theorem finite_weighted_carrier_metric_density (R : realType) n m
    (mu : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) -> \bar R)
    (k : R_n R n -> R) :
  is_measure mu -> is_borel_regular_measure mu -> mu setT < +oo ->
  summable_real_functions mu k -> (forall x, (0 <= k x)%R) ->
  measure_almost_everywhere mu
    [set x | partial_function_graph (metric_density m mu) x 1] ->
  measure_almost_everywhere mu [set x | partial_function_graph
    (metric_density m (measure_with_density mu (real_total_integrand k))) x (k x)%:E].
Proof.
move=> hMu hBorel hFinite hK hNonnegative hDensity.
pose X := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
have hContext := @finite_euclidean_norm_centered_derivation_context R n mu hMu hBorel hFinite.
have hDerivate := summable_nonnegative_density_original_derivate hContext hK hNonnegative.
have hPositive : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand k)).
  apply: (@measure_almost_everywhere_mono R X mu hMu setT _ _
    (measure_almost_everywhere_true hMu)) => x _.
  exists (k x)%:E; split.
  - exact: (real_total_integrand_graph k x _).2 (erefl _).
  - by rewrite lee_fin; exact: hNonnegative.
have hNu := @measure_with_density_is_measure R X mu hMu
  (real_total_integrand k) hPositive.
apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _
  (measure_almost_everywhere_and hMu hDerivate hDensity)) => x [hD hOne].
exact: relative_derivate_metric_density_one
  (derivation_context_measure hContext) hNu (hNonnegative x) hD hOne.
Qed.
