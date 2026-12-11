(** Federer (1969), 4.1.29, p. 386: elementary laws of the original
    global and local Lipschitz neighbourhood retractions. The proofs
    use the relative-domain definitions of 2.2.7, p. 64. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import LipschitzUP LipschitzBasic
  EuclideanSubmanifoldUP LipschitzNeighbourhoodRetractUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [metric_lipschitz_on_subset]: restriction of the
    neighbourhood map in 4.1.29, p. 386, preserves its finite bound;
    this is the distance inequality of 2.2.7, p. 64. *)
Lemma metric_lipschitz_on_subset (R : realType) (X Y : metricType R)
    (A B : set X) (f : X -> Y) :
  B `<=` A -> @is_metric_lipschitz R X Y A f ->
    @is_metric_lipschitz R X Y B f.
Proof.
move=> hBA [L [hL hBound]]; exists L; split; first exact: hL.
exact: (@metric_lipschitz_bound_restrict R X Y A B f L hBA hBound).
Qed.

(** Source for [metric_local_lipschitz_on_subset]: the local
    regularity of the map in 4.1.29, p. 386, is preserved on
    every smaller domain, by the relative definition in 2.2.7, p. 64. *)
Lemma metric_local_lipschitz_on_subset (R : realType)
    (X Y : metricType R) (A B : set X) (f : X -> Y) :
  B `<=` A -> @is_locally_metric_lipschitz R X Y A f ->
    @is_locally_metric_lipschitz R X Y B f.
Proof.
move=> hBA hLocal x hx.
have [V [hV hLip]] := hLocal x (hBA x hx).
exists V; split; first exact: hV.
apply: (@metric_lipschitz_on_subset R X Y (A `&` V) (B `&` V) f _ hLip).
by move=> y [hy hVy]; split; first exact: hBA y hy.
Qed.

(** Source for [metric_neighbourhood_retraction_in_ambient]:
    the neighbourhood and hence A lie in U in 4.1.29, p. 386.
    This also covers empty relative domains. *)
Lemma metric_neighbourhood_retraction_in_ambient (R : realType)
    (X : metricType R) (U A W : set X) (r : X -> X)
    (hG : @is_metric_neighbourhood_retraction_geometry R X U A W r) :
  W `<=` U.
Proof.
have [O [hO hW]] := @metric_neighbourhood_retraction_relative_open
  R X U A W r hG.
move=> x hx; rewrite hW in hx; exact: hx.1.
Qed.

(** Source for [metric_neighbourhood_retraction_image]: saying
    that the map retracts its neighbourhood onto A in 4.1.29,
    p. 386, includes exact equality of its image with A. *)
Lemma metric_neighbourhood_retraction_image (R : realType)
    (X : metricType R) (U A W : set X) (r : X -> X)
    (hG : @is_metric_neighbourhood_retraction_geometry R X U A W r) :
  r @` W = A.
Proof.
apply: funext=> y; apply: propext; split.
- move=> [x hx <-].
  exact: (@metric_neighbourhood_retraction_range R X U A W r hG x hx).
- move=> hy; exists y.
  + exact: (@metric_neighbourhood_retraction_contains R X U A W r hG y hy).
  + exact: (@metric_neighbourhood_retraction_fixed R X U A W r hG y hy).
Qed.

(** Source for [metric_neighbourhood_retraction_idempotent]:
    the fixed-point requirement of 4.1.29, p. 386, makes the
    retraction idempotent on its original neighbourhood. *)
Lemma metric_neighbourhood_retraction_idempotent (R : realType)
    (X : metricType R) (U A W : set X) (r : X -> X)
    (hG : @is_metric_neighbourhood_retraction_geometry R X U A W r)
    x : W x -> r (r x) = r x.
Proof.
move=> hx.
exact: (@metric_neighbourhood_retraction_fixed R X U A W r hG (r x)
  (@metric_neighbourhood_retraction_range R X U A W r hG x hx)).
Qed.

(** Source for [metric_neighbourhood_retraction_fixed_iff]:
    the points fixed in the neighbourhood are exactly A,
    by the range and identity clauses of 4.1.29, p. 386. *)
Lemma metric_neighbourhood_retraction_fixed_iff (R : realType)
    (X : metricType R) (U A W : set X) (r : X -> X)
    (hG : @is_metric_neighbourhood_retraction_geometry R X U A W r)
    x : W x -> (r x = x <-> A x).
Proof.
move=> hx; split.
- move=> hFixed; rewrite -hFixed.
  exact: (@metric_neighbourhood_retraction_range R X U A W r hG x hx).
- exact: (@metric_neighbourhood_retraction_fixed R X U A W r hG x).
Qed.

(** Source for [metric_neighbourhood_retraction_restrict]:
    a smaller neighbourhood containing A has the same retraction,
    supporting the definition in 4.1.29, p. 386. *)
Lemma metric_neighbourhood_retraction_restrict (R : realType)
    (X : metricType R) (U A W D : set X) (r : X -> X)
    (hG : @is_metric_neighbourhood_retraction_geometry R X U A W r) :
  relatively_open_set U D -> A `<=` D -> D `<=` W ->
    @is_metric_neighbourhood_retraction_geometry R X U A D r.
Proof.
move=> hD hAD hDW; constructor.
- exact: hD.
- exact: hAD.
- move=> x hx; exact: (@metric_neighbourhood_retraction_range
    R X U A W r hG x (hDW x hx)).
- exact: (@metric_neighbourhood_retraction_fixed R X U A W r hG).
Qed.

(** Source for [metric_lipschitz_neighbourhood_retraction_restrict]:
    restriction to a smaller neighbourhood preserves the original
    global alternative in 4.1.29, p. 386. *)
Lemma metric_lipschitz_neighbourhood_retraction_restrict
    (R : realType) (X : metricType R) (U A W D : set X)
    (r : X -> X) :
  @is_metric_lipschitz_neighbourhood_retraction R X U A W r ->
  relatively_open_set U D -> A `<=` D -> D `<=` W ->
    @is_metric_lipschitz_neighbourhood_retraction R X U A D r.
Proof.
move=> [hG hLip] hD hAD hDW; split.
- exact: (@metric_neighbourhood_retraction_restrict
    R X U A W D r hG hD hAD hDW).
- exact: (@metric_lipschitz_on_subset R X X W D r hDW hLip).
Qed.

(** Source for [metric_local_lipschitz_neighbourhood_retraction_restrict]:
    restriction preserves the original local alternative in
    4.1.29, p. 386, without requiring a global Lipschitz constant. *)
Lemma metric_local_lipschitz_neighbourhood_retraction_restrict
    (R : realType) (X : metricType R) (U A W D : set X)
    (r : X -> X) :
  @is_metric_local_lipschitz_neighbourhood_retraction R X U A W r ->
  relatively_open_set U D -> A `<=` D -> D `<=` W ->
    @is_metric_local_lipschitz_neighbourhood_retraction R X U A D r.
Proof.
move=> [hG hLip] hD hAD hDW; split.
- exact: (@metric_neighbourhood_retraction_restrict
    R X U A W D r hG hD hAD hDW).
- exact: (@metric_local_lipschitz_on_subset R X X W D r hDW hLip).
Qed.

(** Source for [metric_lipschitz_neighbourhood_retract_local]:
    a global neighbourhood retraction is also a local one,
    by 2.2.7, p. 64, in the definition of 4.1.29, p. 386. *)
Lemma metric_lipschitz_neighbourhood_retract_local
    (R : realType) (X : metricType R) (U A : set X) :
  @is_metric_lipschitz_neighbourhood_retract R X U A ->
    @is_metric_local_lipschitz_neighbourhood_retract R X U A.
Proof.
move=> [W [r [hG hLip]]]; exists W,r; split; first exact: hG.
exact: (@metric_lipschitz_is_local R X X W r hLip).
Qed.

(** Source for [metric_lipschitz_neighbourhood_retract_empty]:
    the empty-set endpoint of the definition in 4.1.29, p. 386.
    Use the empty neighbourhood and identity; no point of U is chosen. *)
Lemma metric_lipschitz_neighbourhood_retract_empty
    (R : realType) (X : metricType R) (U : set X) :
  @is_metric_lipschitz_neighbourhood_retract R X U set0.
Proof.
exists set0, (fun x : X => x); split.
- constructor.
  + exists set0; split; first exact: open0.
    apply: funext=> x; apply: propext; by split=> [[]|[_ []]].
  + by move=> x [].
  + by move=> x [].
  + by move=> x [].
- apply: metric_lipschitz_of_bound.
  exact: (@least_metric_lipschitz_bound R X X set0 (fun x : X => x) 0
    (@metric_lipschitz_empty R X X (fun x : X => x))).
Qed.

(** Source for [metric_local_lipschitz_neighbourhood_retract_empty]:
    the local empty-set endpoint of 4.1.29, p. 386. *)
Lemma metric_local_lipschitz_neighbourhood_retract_empty
    (R : realType) (X : metricType R) (U : set X) :
  @is_metric_local_lipschitz_neighbourhood_retract R X U set0.
Proof.
apply: metric_lipschitz_neighbourhood_retract_local.
exact: metric_lipschitz_neighbourhood_retract_empty.
Qed.
