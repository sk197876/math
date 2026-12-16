(** Kolasiński, proof of Lemma 10.11. Convert a vanishing
    error density with threshold epsilon times the radius power
    into the corresponding threshold using distance to the centre.
    Sum the bounds on the dyadic annuli around the centre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import MetricClosedBalls MetricDensities PartialFunctionUP MeasureUP MeasureRestriction.
From Santilli2019d Require Import DyadicDensityThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SetToFunctionDyadicDensity.
Variables (R : realType) (X : metricType R) (m k : nat).
Variables (mu : set X -> \bar R) (a : X) (error : X -> R).
Local Notation B r := (@metric_closed_ball R X a r).

Theorem mk2_10_11_dyadic_error_density :
  (0 < m)%N -> is_measure mu ->
  (forall e eta : R, 0 < e -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (mu (B r `&` [set z | (e*r^+k < error z)%R]) <= (eta*r^+m)%:E)%E) ->
  forall e : R, 0 < e ->
    partial_function_graph (metric_density m
      (measure_restrict mu ([set z | e*(mdist a z)^+k < error z] `\` [set a]))) a 0%E.
Proof.
exact: (@santilli_3_6_dyadic_density_threshold R X m k mu a error).
Qed.

End SetToFunctionDyadicDensity.
