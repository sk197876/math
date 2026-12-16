(** Kolasiński, Lemma 9.22. The coincidence set is measurable:
    on the measurable base it is the zero set of the extended
    continuous matching distance from the repeated barycentre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import LipschitzUP NormMetricScaleContinuity RealMetricBackground
  MeasureUP MeasureBasic MeasureFiniteClosure BorelRegularMeasureUP TopologicalBorel.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import DecayMatchingExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCoincidenceMeasurable.
Variables (R : realType) (X Y : metricType R) (Q : nat).
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation QM := [the metricType R of M].
Variables (mu : set X -> \bar R) (E : set X) (f : X -> M) (g : X -> Y) (Lambda : R).
Local Notation repeated y := (menne_repeated_point Q y).
Local Notation L := (Lambda*(1+Num.sqrt (Q%:R : R))).

Theorem mk2_9_22_coincidence_measurable :
  (0 < Q)%N -> Lambda <= (Q%:R)^-1 -> is_measure mu -> is_borel_regular_measure mu ->
  measure_measurable mu E -> is_metric_lipschitz_bound E f Lambda -> is_metric_lipschitz_bound E g Lambda ->
  measure_measurable mu (E `&` [set x | f x = repeated (g x)]).
Proof.
move=> Q0 Lambda_Q measure_mu regular_mu measurable_E lip_f lip_g.
have [K [agrees [lip_K _]]] := @mk2_9_22_matching_height_extension R X Y Q E f g g Lambda Q0 Lambda_Q lip_f lip_g.
pose F (x : X) : real_line_metric R := K x.
have continuous_F := @metric_fixed_lipschitz_continuous R X (real_line_metric R) F L lip_K.1
  (fun x y => lip_K.2 x y I I).
pose C := F @^-1` [set (0:real_line_metric R)].
have closed_zero : closed [set (0:real_line_metric R)].
  exact: (compact_closed (@metric_hausdorff R (real_line_metric R)) (@compact_set1 (real_line_metric R) 0)).
have closed_C : closed C := (continuous_closedP F).1 continuous_F _ closed_zero.
have same : E `&` [set x | f x = repeated (g x)] = E `&` C.
  apply/seteqP; split=> x [Ex cond]; split=> //.
  - change (K x = 0).
    by rewrite (agrees x Ex) cond menne_matching_distancexx.
  change (K x = 0) in cond; rewrite (agrees x Ex) in cond.
  change (mdist (f x : QM) (repeated (g x) : QM) = 0) in cond.
  case: (pselect (f x = repeated (g x)))=> // different.
  have positive : 0 < mdist (f x : QM) (repeated (g x) : QM) by rewrite mdist_gt0; apply/eqP.
  by rewrite cond ltxx in positive.
rewrite same.
exact: (@measure_measurable_intersection R X mu measure_mu E C measurable_E
  (borel_regular_borel_measurable measure_mu regular_mu (closed_borel_set closed_C))).
Qed.

End DecayCoincidenceMeasurable.
