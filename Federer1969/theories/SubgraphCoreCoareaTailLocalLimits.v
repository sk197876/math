(** Federer (1969), 4.5.9 (3), p. 494. Approximate lower and upper
    limits are unchanged by modifications outside an open neighbourhood,
    as needed in the compact-support reduction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions CenteredBallRelations
  EuclideanApproximateContext LocalZeroDensity MeasureSetDensity
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasureApproximateOrderLimits ExtendedRealBounds SubgraphCurrentHead.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SubgraphCoreCoareaTailLocalLimits.
Variable R : realType.
Variable n : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of X]).

(** Source for [subgraph_core_coarea_tail_local_limits]: the
    reduction to compact support in Federer 4.5.9 (3), p. 494.
    The threshold sets of 2.9.12 have the same zero-density status
    when the functions agree on an open neighbourhood of the point. *)
Lemma subgraph_core_coarea_tail_local_limits (f g : X -> R)
    (W : set X) (x : X) : open W -> W x ->
  (forall z, W z -> f z = g z) ->
  subgraph_current_lower f x = subgraph_current_lower g x /\
  subgraph_current_upper f x = subgraph_current_upper g x.
Proof.
move=> hW hx hEq.
have hSame (J : set (\bar R)) :
    partial_function_graph (measure_set_density Leb V
      (~` partial_function_preimage (subgraph_current_function f) J)) x 0 ->
    partial_function_graph (measure_set_density Leb V
      (~` partial_function_preimage (subgraph_current_function g) J)) x 0.
  move=> hDensity.
  apply: (@local_zero_density_mono R X Leb V _ _ W x
    (euclidean_approximate_context R n) hW hx _ hDensity) => z hz.
  by rewrite /subgraph_current_function !partial_function_total_preimage
    /= (hEq z hz).
have hSym (J : set (\bar R)) :
    partial_function_graph (measure_set_density Leb V
      (~` partial_function_preimage (subgraph_current_function g) J)) x 0 ->
    partial_function_graph (measure_set_density Leb V
      (~` partial_function_preimage (subgraph_current_function f) J)) x 0.
  move=> hDensity.
  apply: (@local_zero_density_mono R X Leb V _ _ W x
    (euclidean_approximate_context R n) hW hx _ hDensity) => z hz.
  by rewrite /subgraph_current_function !partial_function_total_preimage
    /= (hEq z hz).
split.
- rewrite /subgraph_current_lower /measure_approximate_lower_limit.
  congr extended_real_sup; apply/seteqP; split=> t.
  + exact: (hSame [set y | (t <= y)%E]).
  exact: (hSym [set y | (t <= y)%E]).
- rewrite /subgraph_current_upper /measure_approximate_upper_limit.
  congr extended_real_inf; apply/seteqP; split=> t.
  + exact: (hSame [set y | (y <= t)%E]).
  exact: (hSym [set y | (y <= t)%E]).
Qed.

End SubgraphCoreCoareaTailLocalLimits.
