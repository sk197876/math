(** Federer (1969), 4.1.29, p. 386: the stated global and local
    Lipschitz maps are genuine continuous retractions of their actual
    relative spaces. Reuse the metric continuity consequence of 2.2.7,
    p. 64, and the original retraction interface of 3.1.19, p. 231. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity MetricSubsetBackground
  MetricSubsetCorestriction RetractionUP
  LipschitzNeighbourhoodRetractUP LipschitzNeighbourhoodRetractBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [metric_local_lipschitz_subdomain_continuous]:
    continuity of the original relative map in 4.1.29, p. 386.
    This supporting consequence of 2.2.7, p. 64, needs no openness
    or closedness of its relative domain D. *)
Lemma metric_local_lipschitz_subdomain_continuous (R : realType)
    (X Y : metricType R) (D : set X) (f : X -> Y) :
  @is_locally_metric_lipschitz R X Y D f ->
    continuous (fun x : metric_subset D => f (val x)).
Proof.
move=> hLocal.
apply: (@metric_local_lipschitz_continuous_whole R
  (metric_subset D) Y (fun x : metric_subset D => f (val x))).
move=> x _.
have [V [hV [L [hL hBound]]]] := hLocal (val x) (set_valP x).
exists [set y : metric_subset D | V (val y)]; split.
- exact: (@metric_subset_inclusion_continuous R X D x V hV).
- exists L; split; first exact: hL.
  split; first exact: hBound.1.
  move=> a b [_ ha] [_ hb].
  change (is_true (mdist (f (val a)) (f (val b)) <=
    L * mdist (val a) (val b))).
  exact: (hBound.2 (val a) (val b)
    (conj (set_valP a) ha) (conj (set_valP b) hb)).
Qed.

(** Source for [metric_local_neighbourhood_retraction_on_subset]:
    a restriction of the retraction in 4.1.29, p. 386,
    to any smaller domain containing A is a continuous retraction
    onto A in the earlier sense of 3.1.19, p. 231. *)
Theorem metric_local_neighbourhood_retraction_on_subset
    (R : realType) (X : metricType R) (U A W D : set X)
    (r : X -> X) :
  @is_metric_local_lipschitz_neighbourhood_retraction R X U A W r ->
  A `<=` D -> D `<=` W -> @is_metric_retraction R X D A r.
Proof.
move=> [hG hLocal] hAD hDW.
have hRange : forall x, D x -> A (r x).
  move=> x hx; exact: (@metric_neighbourhood_retraction_range
    R X U A W r hG x (hDW x hx)).
have hFixed : forall x, A x -> r x = x :=
  @metric_neighbourhood_retraction_fixed R X U A W r hG.
refine (@Build_is_metric_retraction R X D A r hAD hRange hFixed _).
apply: metric_subset_corestriction_continuous.
apply: metric_local_lipschitz_subdomain_continuous.
exact: (@metric_local_lipschitz_on_subset R X X W D r hDW hLocal).
Qed.

(** Source for [metric_neighbourhood_retraction_on_subset]:
    the global alternative in 4.1.29, p. 386, supplies the
    actual continuous retraction on every smaller domain containing A.
    No extension beyond the original neighbourhood is assumed. *)
Theorem metric_neighbourhood_retraction_on_subset
    (R : realType) (X : metricType R) (U A W D : set X)
    (r : X -> X) :
  @is_metric_lipschitz_neighbourhood_retraction R X U A W r ->
  A `<=` D -> D `<=` W -> @is_metric_retraction R X D A r.
Proof.
move=> [hG hLip] hAD hDW.
apply: (@metric_local_neighbourhood_retraction_on_subset
  R X U A W D r _ hAD hDW).
split; first exact: hG.
exact: (@metric_lipschitz_is_local R X X W r hLip).
Qed.
