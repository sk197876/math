(** Federer (1969), 4.3.11, pp. 448–449:
    the relative closure hypotheses leave compact
    boundary pieces in each stratum. A new cut
    boundary disjoint from the prescribed fibre
    stays away from nearby levels by compactness. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology.
From Federer Require Import MetricClosedBalls MetricOpenShrinking.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_transverse_compact_boundary_piece]: restrict
    the closure condition of Federer 4.3.11, p. 448, to the
    compact original boundary carrier in the chart. *)
Lemma slice_transverse_compact_boundary_piece (R : realType) (X : metricType R)
    (K H L : set X) :
  compact K -> K `<=` H -> H `&` closure L `<=` L ->
  compact (K `&` L).
Proof.
move=> hK hKH hRel.
have e : K `&` L=K `&` closure L.
  apply/seteqP; split=> x [hx hL]; split=> //.
  - exact: (@subset_closure X L x hL).
  exact: (@hRel x (conj (@hKH x hx) hL)).
rewrite e.
exact: (compact_closedI hK (@closed_closure X L)).
Qed.

(** Source for [slice_transverse_avoid_compact_levels]: localize
    Federer 4.3.11, p. 449, on a target neighbourhood when a
    compact artificial boundary is disjoint from the chosen
    level. The closed balls are those of 2.7.16, p. 135. *)
Lemma slice_transverse_avoid_compact_levels (R : realType) (X Y : metricType R)
    (K : set X) (f : X->Y) (z : Y) :
  compact K -> continuous f ->
  (forall x,K x -> f x<>z) ->
  exists r : R, 0<r /\ forall x,K x -> ~ @metric_closed_ball R Y z r (f x).
Proof.
move=> hK hf hAvoid.
have hF := continuous_compact (continuous_subspaceT hf) hK.
have hO := closed_openC (compact_closed (@metric_hausdorff R Y) hF).
have hz : (~` (f @` K)) z by move=> [x hx he]; exact: (@hAvoid x hx he).
have [r [hr hR]] := @metric_open_contains_closed_ball R Y (~` (f @` K)) z hO hz.
exists r; split=> // x hx hBall.
apply: (@hR (f x) hBall).
by exists x.
Qed.
