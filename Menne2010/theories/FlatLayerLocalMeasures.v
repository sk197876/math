(** Menne (2010), 3.1, p. 379.
    Local agreement of weight measures transports support
    and density through restrictions to smaller balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import MetricClosedBalls MetricDensities PositiveRadiusEventualCongruence
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureSupportUP MeasureSupport PartialFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerLocalMeasures.
Variables (R : realType) (X : metricType R) (k : nat).
Variables (mu nu : set X -> \bar R) (U : set X).

Theorem menne_flat_layer_local_measure_values (x : X) :
  is_measure mu -> is_measure nu -> open U -> U x ->
  (forall A, A `<=` U -> mu A = nu A) ->
  (measure_support mu x <-> measure_support nu x) /\
  (forall c, partial_function_graph (metric_density k mu) x c <->
    partial_function_graph (metric_density k nu) x c).
Proof.
move=> measure_mu measure_nu open_U in_U agree.
have one_direction (alpha beta : set X -> \bar R) : is_measure beta ->
    (forall A, A `<=` U -> alpha A = beta A) ->
    measure_support alpha x -> measure_support beta x.
  move=> measure_beta agree_alpha in_support.
  apply: (measure_support_neighborhood_law (@measure_support_specification R X beta) x).2.
  move=> O open_O in_O zero_O.
  have in_both : (O `&` U) x := conj in_O in_U.
  have open_both := openI open_O open_U.
  have sub_O : O `&` U `<=` O by move=> y hy; exact: hy.1.
  have zero_inter := @measure_null_subset R X beta measure_beta _ _ sub_O zero_O.
  have nonzero := (measure_support_neighborhood_law (@measure_support_specification R X alpha) x).1
    in_support (O `&` U) open_both in_both.
  by apply: nonzero; rewrite (agree_alpha (O `&` U) (fun y hy => hy.2)).
split.
- split.
  + exact: one_direction mu nu measure_nu agree.
  + by apply: one_direction measure_mu _ => A A_U; rewrite agree.
- have [e e0 outside] := (metricType_numDomainType.nbhs_mdistP x U).1
    (open_nbhs_nbhs (conj open_U in_U)).
  have ratios t : 0 < t < e -> metric_ball_density k mu x t = metric_ball_density k nu x t.
    move=> /andP [_ te].
    rewrite /metric_ball_density (agree (@metric_closed_ball R X x t)) //.
    by move=> y hy; exact: outside y (le_lt_trans hy te).
  have [upper lower] := @positive_radius_limits_eventual_congr R
    (metric_ball_density k mu x) (metric_ball_density k nu x) e e0 ratios.
  move=> c; rewrite !metric_density_graph /upper_metric_density /lower_metric_density upper lower.
  reflexivity.
Qed.

End FlatLayerLocalMeasures.
