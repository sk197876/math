(** Federer (1969), 4.3.3, p. 440: the original scalar coefficient
    has a full-measure Lebesgue set by 2.9.9. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanClosedBallGrowth
  EuclideanNoncenteredVitali RealLineSeparability UniformGrowthCenteredVitali
  MeasureDerivationContext MetricClosedBalls CenteredBallRelations LebesguePointBallMeans
  MeasureLebesgueSet MeasurableDistanceTo PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialZeroExtension MeasureUP MeasureAlmostUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP
  MeasureSubsetIntegral SummableSubsetRestriction SummableRealFunctionUP
  SummableRealArithmetic MetricLebesguePoints.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [slice_top_lebesgue_points]: supporting application
    of Federer 2.9.9 to the original summable real coefficient of
    4.3.3, p. 440. The Lebesgue set has full measure. *)
Lemma slice_top_lebesgue_points (R : realType) n
    (q : R_n R n -> R) :
  let XI := inner_metric_space (@euclidean_inner_productP R n) in
  let Leb := @euclidean_lebesgue_measure R n in
  let q0 := partial_function_total (fun x : XI => (q x : real_line_metric R)) in
  is_measure_measurable_function Leb q0 ->
  is_measure_summable Leb (real_total_integrand q) ->
  measure_almost_everywhere Leb
    (measure_lebesgue_set Leb (@centered_closed_ball_relation R
      [the metricType R of XI]) q0).
Proof.
move=> XI Leb q0 hqMeas hq.
have hLeb := euclidean_lebesgue_is_measure R n.
have [D [hCount hDense]] := real_line_countable_dense R.
have hClass := @euclidean_lebesgue_derivation_class R n.
have hCtx : @is_measure_derivation_context R [the metricType R of XI] Leb
    (@centered_closed_ball_relation R [the metricType R of XI]).
  constructor; first exact: hClass.
  apply: (@uniform_fivefold_growth_centered_vitali
    R [the metricType R of XI] Leb 1 ((5 : R) ^+ n + 2) hClass ltr01).
    have hFive : 0 <= (5 : R) ^+ n by apply: exprn_ge0; rewrite ler0n.
    by lra.
  move=> y _ r hr _.
  have hr5 : 0 < 5 * r by rewrite mulr_gt0 // ltr0n.
  have hQ s (hs : 0 < s) :
      Leb (@metric_closed_ball R [the metricType R of XI] y s) =
        (euclidean_closed_unit_volume R n * s ^+ n)%:E.
    exact: (@euclidean_closed_ball_measure R n y s hs).
  have hVol : 0 < euclidean_closed_unit_volume R n * r ^+ n.
    by apply: mulr_gt0; [exact: (euclidean_closed_unit_volume_laws R n).2 |
      rewrite exprn_gt0].
  rewrite (hQ _ hr5) (hQ _ hr) -EFinM lte_fin exprMn mulrCA ltr_pM2r //.
  by lra.
apply: (@metric_lebesgue_points_almost_everywhere R [the metricType R of XI]
  [the metricType R of real_line_metric R] Leb
  (@centered_closed_ball_relation R [the metricType R of XI]) q0 0 D
  hCtx hqMeas hCount hDense).
move=> A _ hA.
have hAbs := @summable_real_absolute R XI Leb hLeb q hq.
have [a ha] := summable_measurable_zero_extension hLeb hA hAbs.
exists a.
apply: (measure_integral_graph_equivalent _ ha)=> x z.
rewrite !partial_function_zero_extension_graph.
have hGraph : partial_function_graph
    (partial_function_postcompose
      (partial_function_total (fun t : XI => (q t : real_line_metric R)))
      (fun v => (mdist v 0)%:E)) x z <->
    partial_function_graph (real_total_integrand (fun t => `|q t|)) x z.
  rewrite real_total_integrand_graph.
  change ((exists b : real_line_metric R,
    (q x : real_line_metric R) = b /\ (mdist b 0)%:E = z) <->
    (`|q x|)%:E = z).
  split; first by move=> [b [<-]]; rewrite real_line_metric_distanceE subr0.
  by move=> hz; exists (q x : real_line_metric R);
    rewrite real_line_metric_distanceE subr0.
by rewrite /q0 /partial_distance_to hGraph.
Qed.
