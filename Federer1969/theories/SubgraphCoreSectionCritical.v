(** Federer (1969), 4.5.9 (14), p. 493. Where the approximate
    height Jacobian vanishes the fibre mass also vanishes almost
    everywhere, by the weighted coarea formula of 3.2.22(3). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric HausdorffMeasure EuclideanHausdorffLebesgue LipschitzUP
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureConullZeroIntegral MeasureSubsetIntegral MeasureApproximateJacobian
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  PartialFunctionSourceRestriction PartialZeroExtension MappingMultiplicity
  RectifiableSetUP RectifiableRestrictedCoareaIntegral CoareaCriticalFibreNull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionCritical.
Variable R : realType.
Variables N m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation H := (@hausdorff_measure R X m).
Local Notation H1 := (@hausdorff_measure R Y 1).
Local Notation hH := (@hausdorff_measure_is_measure R X m).
Variable h : X -> Y.
Local Notation J A := (measure_approximate_jacobian (measure_restrict H A) m 1
  (partial_function_source_restrict A (partial_function_total h))).

(** Source for [subgraph_core_section_critical_fibre_null]: in
    Federer 4.5.9 (14), p. 493, the intrinsic height Jacobian gives
    zero integrated fibre measure on each measurable critical part of
    the compact rectifiable carrier. The source coarea of 3.2.22(3)
    allows an almost-everywhere zero Jacobian on the part. *)
Lemma subgraph_core_section_critical_fibre_null (B A : set X) (Z : set Y)
    (j : X -> R) :
  (0 < m)%N -> is_metric_lipschitz setT h ->
  @is_measure_m_rectifiable R X H m B -> measure_measurable H B ->
  measure_measurable H A -> A `<=` B ->
  @is_measure_m_rectifiable R Y H1 1 Z -> measure_measurable H1 Z ->
  (forall x, A x -> Z (h x)) ->
  is_partial_function_total_extension (J B) j ->
  measure_almost_everywhere_on H A [set x | j x = 0] ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R 1)
    [set y : Y | @hausdorff_measure R X (m - 1) (mapping_fibre h A y) = 0%E].
Proof.
move=> hm hLip hRect hB hA hAB hRectZ hZ hRange hJ hZero.
have [a [hInt hFib]] := @rectifiable_restricted_coarea_integral R m N 1 1 B A Z
  h j hm hRect hB hA hAB hRectZ hZ hLip hRange hJ.
have hZeroInt : is_measure_subset_integral H A
    (partial_function_total (fun x : X => (j x)%:E)) 0%E.
  apply: (@measure_almost_zero_integral R X H hH).
  apply: (measure_almost_everywhere_mono hH _
    ((measure_almost_everywhere_on_implication _ _ _).1 hZero)) => x hx.
  apply/partial_function_zero_extension_graph.
  case: (pselect (A x)) => hxA; last by right.
  left; split; first exact: hxA.
  by change ((j x)%:E = 0%E); rewrite (hx hxA).
have eA : a = 0%E := measure_integral_unique hInt hZeroInt.
have eY : H1 = @euclidean_lebesgue_measure R 1.
  apply: funext => D; exact: (@euclidean_hausdorff_spherical_lebesgue R 1 D).1.
rewrite eY eA in hFib.
exact: (@coarea_zero_fibre_integral_almost_null R N 1 (m - 1) h A hFib).
Qed.

End SubgraphCoreSectionCritical.
