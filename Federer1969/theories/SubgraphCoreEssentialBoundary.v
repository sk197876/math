(** Federer (1969), 4.5.9(5). Points outside C are points of
    density zero of either the subgraph or its complement.
    The strict height gap survives on a small ambient ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric NormalTopSlab
  EuclideanCoordinateMetric EuclideanLebesgueDimensions
  EuclideanClosedBallVolume EuclideanNoncenteredVitali EuclideanZeroDensityUnion
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction
  MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasureSetDensity CenteredBallRelations
  CenteredNullSetDensity MetricClosedBalls MetricDensities
  RealMetricBackground StructureBorelOrderCriterion ExtendedRealOrderTopology
  CountableOrderIntervals MeasurableFunctionUP SummableRealFunctionUP
  SubgraphCurrentHead SubgraphApproximateHeight SubgraphShearLipschitz
  SubgraphCoreDensityThreshold SubgraphCoreCylinders.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEssentialBoundary.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation L k := (@euclidean_lebesgue_measure R k).
Local Notation p := (@normal_top_projection R n).
Local Notation H := (@normal_top_height R n).
Variable f : R_n R n -> R.
Hypothesis hF : is_measure_measurable_function (L n) (real_total_integrand f).
Local Notation G := (subgraph_current_region f).
Local Notation C := (subgraph_current_core f).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation negligible E x :=
  (partial_function_graph (measure_set_density (L n) V E) x 0%E).
Local Notation eqGood := [set x : Z | subgraph_current_upper f x = (f x)%:E].

(** Source for [subgraph_core_exception_negligible]: the almost-everywhere
    replacement of the approximate upper limit by the original height
    in the subgraph, using 2.9.13. *)
Lemma subgraph_core_exception_negligible (x : Z) : negligible (~` eqGood) x.
Proof.
have hEq := @subgraph_approximate_upper_almost_equal R n f hF.
apply: (@centered_null_set_density_zero R _ (L n) (~` eqGood) x
  (euclidean_lebesgue_is_measure R n)) hEq.
move=> y r hr; split; first exact: euclidean_closed_ball_positive.
by rewrite euclidean_closed_ball_normalized_volume ?fin_numE ?ltW.
Qed.

(** Source for [subgraph_core_measurable_rays]: real-height rays are
    Lebesgue measurable in the proof of 4.5.9(5), by 2.3.2(2). *)
Lemma subgraph_core_measurable_rays (t : R) :
  measure_measurable (L n) [set x : Z | t < f x] /\
  measure_measurable (L n) [set x : Z | f x < t].
Proof.
have h := @subgraph_measurable_real_function R n f hF.
split.
- have hR := measurable_function_open_preimage h
    (@order_strict_upper_ray_open _ [the orderTopologicalType _ of R^o] t).
  by rewrite partial_function_total_preimage in hR.
have hR := measurable_function_open_preimage h
  (@order_strict_lower_ray_open _ [the orderTopologicalType _ of R^o] t).
by rewrite partial_function_total_preimage in hR.
Qed.

(** Source for [subgraph_core_height_ball_bound]: the orthogonal height
    is nonexpanding, as used in the proof of Federer 4.5.9(5). *)
Lemma subgraph_core_height_ball_bound (a z : X) d :
  metric_closed_ball a d z -> `|H z - H a| <= d.
Proof.
move=> hz; rewrite subgraph_height_sub normal_top_height_value.
apply: le_trans (@euclidean_coordinate_norm_bound R (n+1) _ (z-a)) _.
have e : z-a = -(a-z) by rewrite opprB.
rewrite e inner_normN.
by move: hz; rewrite /metric_closed_ball /= inner_metric_distanceE.
Qed.

(** Source for [subgraph_core_contains_essential_boundary]: the
    containment cited in 4.5.13 and proved in 4.5.9(5). Here the
    density-zero alternatives state that containment directly. *)
Theorem subgraph_core_contains_essential_boundary (a : X) :
  ~ C a ->
  partial_function_graph (metric_density (n+1) (measure_restrict (L (n+1)) G)) a
    0%E \/
  partial_function_graph (metric_density (n+1) (measure_restrict (L (n+1)) (~`
    G))) a 0%E.
Proof.
move=> hC.
have hBad : measure_measurable (L n) (~` eqGood).
  exact: (measure_null_measurable (euclidean_lebesgue_is_measure R n)
    (@subgraph_approximate_upper_almost_equal R n f hF)).
case: (ltP (subgraph_current_upper f (p a)) (H a)%:E) => hUp.
- left.
  have [q [hq hqa]] := @extended_rationals_order_dense R _ _ hUp.
  pose t := (ratr q : R).
  have hta : t < H a by move: hqa; rewrite lte_fin.
  pose d := (H a - t)/2.
  have hd : 0 < d by rewrite /d divr_gt0 ?subr_gt0 ?ltr0n.
  pose E := [set x : Z | t < f x] `|` ~` eqGood.
  have hE := measure_measurable_union (euclidean_lebesgue_is_measure R n)
    (subgraph_core_measurable_rays t).1 hBad.
  have hEZ : negligible E (p a).
    exact: (euclidean_zero_density_union
      (@subgraph_core_upper_threshold_density R n f (p a) t hq)
      (subgraph_core_exception_negligible (p a))).
  apply: (@subgraph_core_cylinder_density_zero R n G E a d hd hE hEZ).
  move=> z hz hZ; case: (pselect (eqGood (p z))) => hEq; last by right.
  left; have hNorm := subgraph_core_height_ball_bound hZ.
  have hLower : -d <= H z - H a by move: hNorm; rewrite ler_norml=> /andP [].
  have hZT : t < H z by rewrite /d in hLower; clear -hLower hta; lra.
  change (is_true ((H z)%:E <= subgraph_current_upper f (p z))%E) in hz.
  change (subgraph_current_upper f (p z) = (f (p z))%:E) in hEq.
  rewrite hEq lee_fin in hz.
  exact: lt_le_trans hZT hz.
right.
have hLow : ((H a)%:E < subgraph_current_lower f (p a))%E.
  rewrite ltNge; apply/negP => hL.
  exact: hC (conj hL hUp).
have [q [haq hq]] := @extended_rationals_order_dense R _ _ hLow.
pose t := (ratr q : R).
have hat : H a < t by move: haq; rewrite lte_fin.
pose d := (t - H a)/2.
have hd : 0 < d by rewrite /d divr_gt0 ?subr_gt0 ?ltr0n.
pose E := [set x : Z | f x < t] `|` ~` eqGood.
have hE := measure_measurable_union (euclidean_lebesgue_is_measure R n)
  (subgraph_core_measurable_rays t).2 hBad.
have hEZ : negligible E (p a).
  exact: (euclidean_zero_density_union
    (@subgraph_core_lower_threshold_density R n f (p a) t hq)
    (subgraph_core_exception_negligible (p a))).
apply: (@subgraph_core_cylinder_density_zero R n (~` G) E a d hd hE hEZ).
move=> z hz hZ; case: (pselect (eqGood (p z))) => hEq; last by right.
left; have hNorm := subgraph_core_height_ball_bound hZ.
have hUpper : H z - H a <= d by move: hNorm; rewrite ler_norml=> /andP [].
have hZT : H z < t by rewrite /d in hUpper; clear -hUpper hat; lra.
have hLZ : f (p z) < H z.
  rewrite ltNge; apply/negP => hh.
  apply: hz; change (is_true ((H z)%:E <= subgraph_current_upper f (p z))%E).
  change (subgraph_current_upper f (p z) = (f (p z))%:E) in hEq.
  by rewrite hEq lee_fin.
exact: lt_trans hLZ hZT.
Qed.
End SubgraphCoreEssentialBoundary.
