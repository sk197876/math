(** Federer (1969), 4.1.29, p. 386, opening definition:
    A (local) Lipschitz neighbourhood retract in U is a subset of U
    onto which a (locally) Lipschitz map retracts a neighbourhood in U.
    The predicates specify the geometry independently of any chosen map.
    Domains are relatively open neighbourhoods. Restricting an original
    neighbourhood to a relatively open one preserves its retraction and
    regularity, as expressed by the restriction laws. No point of A is
    selected, so the empty retract is included. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import LipschitzUP EuclideanSubmanifoldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [is_metric_neighbourhood_retraction_geometry]:
    the neighbourhood, image and identity requirements in the definition
    of 4.1.29, p. 386. Relative openness keeps the ambient U arbitrary;
    later current applications retain their original open U. *)
Record is_metric_neighbourhood_retraction_geometry (R : realType)
    (X : metricType R) (U A W : set X) (r : X -> X) : Prop := {
  (** Source for [metric_neighbourhood_retraction_relative_open]:
      the neighbourhood is taken inside U, 4.1.29, p. 386. *)
  metric_neighbourhood_retraction_relative_open : relatively_open_set U W;
  (** Source for [metric_neighbourhood_retraction_contains]:
      the retract is contained in that neighbourhood, 4.1.29, p. 386. *)
  metric_neighbourhood_retraction_contains : forall x, A x -> W x;
  (** Source for [metric_neighbourhood_retraction_range]: the map
      takes its neighbourhood into A, 4.1.29, p. 386. *)
  metric_neighbourhood_retraction_range : forall x, W x -> A (r x);
  (** Source for [metric_neighbourhood_retraction_fixed]: points of
      A are fixed by the map, 4.1.29, p. 386. *)
  metric_neighbourhood_retraction_fixed : forall x, A x -> r x = x
}.

(** Source for [is_metric_lipschitz_neighbourhood_retraction]:
    the global Lipschitz alternative in 4.1.29, p. 386.
    Its constant is finite on the original neighbourhood W. *)
Definition is_metric_lipschitz_neighbourhood_retraction (R : realType)
    (X : metricType R) (U A W : set X) (r : X -> X) : Prop :=
  @is_metric_neighbourhood_retraction_geometry R X U A W r /\
    @is_metric_lipschitz R X X W r.

(** Source for [is_metric_local_lipschitz_neighbourhood_retraction]:
    the local Lipschitz alternative in 4.1.29, p. 386.
    Regularity is relative to W, as in 2.2.7, p. 64. *)
Definition is_metric_local_lipschitz_neighbourhood_retraction
    (R : realType) (X : metricType R) (U A W : set X)
    (r : X -> X) : Prop :=
  @is_metric_neighbourhood_retraction_geometry R X U A W r /\
    @is_locally_metric_lipschitz R X X W r.

(** Source for [is_metric_lipschitz_neighbourhood_retract]:
    the existence assertion defining a Lipschitz neighbourhood retract
    in 4.1.29, p. 386. A retraction is not chosen by this predicate. *)
Definition is_metric_lipschitz_neighbourhood_retract (R : realType)
    (X : metricType R) (U A : set X) : Prop :=
  exists W : set X, exists r : X -> X,
    @is_metric_lipschitz_neighbourhood_retraction R X U A W r.

(** Source for [is_metric_local_lipschitz_neighbourhood_retract]:
    the local existence assertion of 4.1.29, p. 386.
    The range and fixed-point laws retain the original set A. *)
Definition is_metric_local_lipschitz_neighbourhood_retract
    (R : realType) (X : metricType R) (U A : set X) : Prop :=
  exists W : set X, exists r : X -> X,
    @is_metric_local_lipschitz_neighbourhood_retraction R X U A W r.

Arguments is_metric_neighbourhood_retraction_geometry
  R X U A W r : clear implicits.
Arguments is_metric_lipschitz_neighbourhood_retraction
  R X U A W r : clear implicits.
Arguments is_metric_local_lipschitz_neighbourhood_retraction
  R X U A W r : clear implicits.
Arguments is_metric_lipschitz_neighbourhood_retract
  R X U A : clear implicits.
Arguments is_metric_local_lipschitz_neighbourhood_retract
  R X U A : clear implicits.
