(** Federer (1969), 4.1.29, p. 386: an open set is a
    Lipschitz neighbourhood retract by its identity map. This
    elementary boundary case also applies to the empty set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import LipschitzUP LipschitzBasic
  LipschitzNeighbourhoodRetractUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [open_metric_lipschitz_neighbourhood_retract]:
    the identity is a Lipschitz retraction of an open set onto itself,
    supporting the definition of 4.1.29, p. 386. *)
Lemma open_metric_lipschitz_neighbourhood_retract (R : realType)
    (X : metricType R) (A : set X) :
  open A -> is_metric_lipschitz_neighbourhood_retract R X setT A.
Proof.
move=> hA; exists A, id; split.
- constructor.
  + exists A; split; first exact: hA.
    apply: funext=> x; apply: propext; by split=> [hx|[_ hx]].
  + by move=> x hx.
  + by move=> x hx.
  + by move=> x hx.
- exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  by move=> x y hx hy; rewrite mul1r.
Qed.

(** Source for [open_metric_local_lipschitz_neighbourhood_retract]:
    the same identity supplies the local alternative in 4.1.29,
    p. 386, including the zero-dimensional separation case. *)
Lemma open_metric_local_lipschitz_neighbourhood_retract (R : realType)
    (X : metricType R) (A : set X) :
  open A -> is_metric_local_lipschitz_neighbourhood_retract R X setT A.
Proof.
move=> hA.
have [V [f [hGeometry hBound]]] :=
  @open_metric_lipschitz_neighbourhood_retract R X A hA.
exists V, f; split; first exact: hGeometry.
exact: metric_lipschitz_is_local hBound.
Qed.
