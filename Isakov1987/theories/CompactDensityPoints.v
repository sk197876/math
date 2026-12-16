(** Isakov (1987), proof of Theorem 1, pp. 281–282. The
    measurable points at which the complement has density zero
    occupy the full measure of the selected compact set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanClosedBallVolume
  EuclideanApproximateContext MeasureDerivationContext MeasureDensityPoints
  DensityMeasurableSets CenteredBallRelations CenteredFiniteDerivateRadiusLimits
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit MeasureRestriction RadonBorelRegularity
  MetricDensities MetricClosedBalls PositiveRadiusLimitCongruence PartialFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem isakov_1_compact_density_points (R : realType) (n : nat)
    (K : set (inner_metric_space (@euclidean_inner_productP R n))) :
  compact K ->
  exists D, [ /\ D `<=` K, measure_measurable (@euclidean_lebesgue_measure R n) D,
    @euclidean_lebesgue_measure R n D = @euclidean_lebesgue_measure R n K &
    forall x, D x -> partial_function_graph
      (metric_density n (measure_restrict (@euclidean_lebesgue_measure R n) (~` K))) x 0%E ].
Proof.
move=> compact_K.
pose X := inner_metric_space (@euclidean_inner_productP R n).
pose L := @euclidean_lebesgue_measure R n.
have measure_L := @euclidean_lebesgue_is_measure R n.
have measured_K := @radon_compact_measurable R X L measure_L (@euclidean_lebesgue_radon R n) K compact_K.
pose B := @centered_closed_ball_relation R X.
pose Q := measure_density_complement_zero_points L B K.
pose D := K `&` Q.
have context := @euclidean_approximate_context R n.
have facts := @density_complement_zero_points_conclusions R X L B K context.
have measured_D := @measure_measurable_intersection R X L measure_L K Q measured_K facts.1.
have null : L (K `\` Q) = 0%E := facts.2.2.2.1 measured_K.
have mass : L D = L K.
  have split := facts.1 K.
  change (L K = (L D + L (K `\` Q))%E) in split.
  by rewrite null adde0 in split.
exists D; split=> //; first by move=> x [].
move=> x [_ density].
pose nu := measure_restrict L (~` K).
have [upper lower] := @centered_finite_derivate_radius_limits R X L nu x 0
  (derivation_context_measure context) density.
have ratios r : 0 < r -> @metric_ball_density R X n nu x r =
    (nu (metric_closed_ball x r)/L (metric_closed_ball x r))%E.
  by move=> r0; rewrite /metric_ball_density /L (euclidean_closed_ball_normalized_volume x (ltW r0)).
have [upper_eq lower_eq] := @positive_radius_limits_congr R (metric_ball_density n nu x)
  (fun r => (nu (metric_closed_ball x r)/L (metric_closed_ball x r))%E) ratios.
by split; [rewrite /upper_metric_density upper_eq upper | rewrite /lower_metric_density lower_eq lower].
Qed.
