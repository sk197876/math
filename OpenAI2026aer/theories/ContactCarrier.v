(** OpenAI (2026), Lemma 4.1. The compact entrance
    boundary and its spatial and scale projections. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactDomain.


Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Carrier.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation Y := (metric_product X [the metricType R of line]).
Variables a c : R.
Variable D : set Y.

Variable E : set X.
Local Notation source := (metric_subset E).
Local Notation entrance := (@aer_contact_entrance R X D E).
Local Notation K := (metric_subset entrance).

(** Source for [aer_contact_space]: blueprint ct:new-projection.
    Regard the first coordinate as an element of E. *)
Definition aer_contact_space (p : K) : source :=
  Sub (val p).1 (mem_set (proj1 (proj2 (set_valP p)))).

(** Source for [aer_contact_time]: blueprint ct:new-boundary.
    The second coordinate is the scale. *)
Definition aer_contact_time (p : K) : line := (val p).2.

(** Source for [aer_contact_space_val]: blueprint ct:new-projection.
    Inclusion into ambient space recovers the first projection. *)
Lemma aer_contact_space_val p : val (aer_contact_space p) = (val p).1.
Proof. by rewrite /aer_contact_space SubK. Qed.

(** Source for [aer_contact_space_continuous]: blueprint ct:new-projection.
    The spatial projection does not increase distances. *)
Lemma aer_contact_space_continuous : continuous aer_contact_space.
Proof.
apply: (@metric_fixed_lipschitz_continuous R [the metricType R of K]
  [the metricType R of source] aer_contact_space 1 ler01)=> p q.
by rewrite mul1r !metric_subset_distanceE !aer_contact_space_val
  metric_product_distanceE le_max lexx.
Qed.

(** Source for [aer_contact_time_continuous]: blueprint ct:new-boundary.
    The scale projection does not increase distances. *)
Lemma aer_contact_time_continuous : continuous aer_contact_time.
Proof.
apply: (@metric_fixed_lipschitz_continuous R [the metricType R of K]
  [the metricType R of line] aer_contact_time 1 ler01)=> p q.
by rewrite mul1r metric_subset_distanceE metric_product_distanceE le_max lexx orbT.
Qed.

(** Source for [aer_contact_point_continuous]: blueprint ct:new-projection.
    The ambient spatial projection is continuous. *)
Lemma aer_contact_point_continuous : continuous (fun p : K => (val p).1).
Proof.
move=> p; exact (@continuous_comp K Y X (fun p => val p) fst p
  (@metric_subset_inclusion_continuous R [the metricType R of Y] entrance p)
  (@first_projection_continuous X line (val p))).
Qed.

(** Source for [aer_contact_raised_continuous]: blueprint ct:contact.
    Moving every point up by a common amount is continuous. *)
Lemma aer_contact_raised_continuous (r : R) :
    continuous (fun p : K => ((val p).1,((val p).2 + r : line))).
Proof.
apply: topological_pair_continuous; first exact: aer_contact_point_continuous.
move=> p; apply: (@continuousD R R^o K aer_contact_time (fun _ => r) p).
- exact (@aer_contact_time_continuous p).
- exact (@cst_continuous K line r p).
Qed.

Hypothesis dom : @aer_contact_domain R X a c D.

(** Source for [aer_contact_carrier_compact]: blueprint ct:new-boundary.
    The set of representatives carries the induced compact metric. *)
Lemma aer_contact_carrier_compact : compact E -> compact (@setT K).
Proof.
move=> ce; apply: compact_metric_subset_whole.
exact (@aer_contact_entrance_compact R X a c D dom E ce).
Qed.

(** Source for [aer_contact_carrier_nonempty]: blueprint ct:new-boundary.
    There are entrance representatives above every point of E. *)
Lemma aer_contact_carrier_nonempty : E !=set0 -> (@setT K) !=set0.
Proof.
move=> ne.
have [p hp] := @aer_contact_entrance_nonempty R X a c D dom E ne.
by exists (Sub p (mem_set hp) : K).
Qed.

(** Source for [aer_contact_time_bounds]: blueprint ct:new-boundary.
    Both inequalities are closed. *)
Lemma aer_contact_time_bounds (p : K) : a <= (val p).2 <= c.
Proof.
have hp : entrance (val p) := set_valP p.
move: hp; case: (val p)=> x s hp.
exact (@aer_contact_boundary_range R X a c D dom x s (proj1 hp)).
Qed.

(** Source for [aer_contact_raised_domain]: blueprint ct:new-continuation.
    A nonnegative vertical increment stays in the continuation set. *)
Lemma aer_contact_raised_domain (p : K) (r : R) :
    0 <= r -> D ((val p).1,(val p).2 + r).
Proof.
move=> rp; have hp : entrance (val p) := set_valP p.
move: hp; case: (val p)=> x s hp.
apply: (@aer_contact_upward R X a c D dom x s _
  (proj1 (proj1 hp))).
by rewrite lerDl.
Qed.
End Carrier.
