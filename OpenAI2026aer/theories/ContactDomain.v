(** OpenAI (2026), Lemma 4.1. The entrance boundary of
    a continuation set. The compact set E may be any compact
    set of representatives of the spatial variable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Domain.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation Y := (metric_product X [the metricType R of line]).
Variables a c : R.
Variable D : set Y.

(** Source for [aer_contact_domain]: blueprint ct:new-continuation.
    These conditions concern the scale and the topology.
    Periodicity in the spatial variable is treated separately. *)
Record aer_contact_domain : Prop := {
  (** Source for [aer_contact_bottom_pos]: ct:new-continuation. *)
  aer_contact_bottom_pos : 0 < a;
  (** Source for [aer_contact_top_gt]: ct:new-continuation. *)
  aer_contact_top_gt : a < c;
  (** Source for [aer_contact_closed]: ct:new-continuation. *)
  aer_contact_closed : closed D;
  (** Source for [aer_contact_bottom_le]: ct:new-continuation. *)
  aer_contact_bottom_le : forall x s, D (x,s) -> a <= s;
  (** Source for [aer_contact_upward]: ct:new-continuation. *)
  aer_contact_upward : forall x s v, D (x,s) -> s <= v -> D (x,v);
  (** Source for [aer_contact_above]: ct:new-continuation. *)
  aer_contact_above : forall x s, c <= s -> D (x,s)
}.

(** Source for [aer_contact_boundary]: blueprint ct:new-continuation.
    The boundary belongs to the domain. The interior is taken
    in the whole product because the bottom scale is positive. *)
Definition aer_contact_boundary : set Y := D `&` (~` interior D).

(** Source for [aer_contact_entrance]: blueprint ct:new-boundary.
    Keep the representatives of the boundary over E. *)
Definition aer_contact_entrance (E : set X) : set Y :=
  aer_contact_boundary `&` (E `*` setT).

Hypothesis dom : aer_contact_domain.

(** Source for [aer_contact_backward]: blueprint ct:new-boundary.
    The scale can be reduced at every interior point. *)
Lemma aer_contact_backward x s : interior D (x,s) -> exists t, t < s /\ D (x,t).
Proof.
move=> inside.
have cv : continuous (fun t : line => (x,t)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> z; exact: cvg_id.
have nb : nbhs (s : line) [set t | D (x,t)] := cv s D inside.
have [r pos nearD] := (metricType_numDomainType.nbhs_mdistP s _).1 nb.
have rp : 0 < r := pos.
exists (s-r/2); split; first by lra.
have h : `|s - (s-r/2)| < r.
  rewrite ltr_norml; by apply/andP; split; lra.
exact: nearD _ h.
Qed.

(** Source for [aer_contact_boundary_range]: blueprint ct:new-boundary.
    The boundary lies between the bottom and top scales. *)
Lemma aer_contact_boundary_range x s :
    aer_contact_boundary (x,s) -> a <= s <= c.
Proof.
move=> [dx out]; apply/andP; split;
  first exact: (@aer_contact_bottom_le dom x s dx).
rewrite leNgt; apply/negP=> cs; apply: out.
have nb : nbhs (s : line) [set t | c < t].
  apply: open_nbhs_nbhs; split; first exact: open_gt.
  exact cs.
have nb' : nbhs ((x,s) : Y) [set p | c < p.2].
  exact: (@second_projection_continuous X line (x,s) _ nb).
apply: filterS nb' => [[z t] gt].
exact: (@aer_contact_above dom z t (ltW gt)).
Qed.

(** Source for [aer_contact_boundary_bottom]: blueprint ct:new-boundary.
    Every point of the domain at the bottom is on its boundary. *)
Lemma aer_contact_boundary_bottom x : D (x,a) -> aer_contact_boundary (x,a).
Proof.
move=> dx; split=> // inside.
have [s [sa ds]] := aer_contact_backward inside.
by have h := @aer_contact_bottom_le dom x s ds; rewrite leNgt sa in h.
Qed.

(** Source for [aer_contact_vertical]: blueprint ct:new-boundary.
    The least admissible scale is attained for every x and
    belongs to the entrance boundary. *)
Lemma aer_contact_vertical x : exists t, aer_contact_boundary (x,t) /\
    forall v, D (x,v) <-> t <= v.
Proof.
pose A := [set s : line | D (x,s)] `&` `[a,c].
have cv : continuous (fun t : line => (x,t)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> z; exact: cvg_id.
have ca : closed [set s : line | D (x,s)].
  apply: (@preimage_closed line Y (fun t => (x,t)) D);
    last exact: aer_contact_closed dom.
  by move=> t _; exact: cv.
have cp : compact A.
  rewrite /A setIC; apply: compact_closedI; last exact ca.
  exact (@segment_compact R a c).
have ne : A !=set0.
  exists c; split; first exact: (@aer_contact_above dom x c (lexx c)).
  by rewrite /= in_itv /= (ltW (aer_contact_top_gt dom)) lexx.
have cvn : continuous (fun t : line => (-t : R^o)).
  move=> t; apply: (@continuousN R R^o line id t); exact: cvg_id.
have [t [[dt atc] maxn]] := @continuous_compact_maximum R line A _
  ne cp cvn.
have low v : D (x,v) -> t <= v.
  move=> dv; case: (leP v c)=> vc.
  - have h : A v.
      by split=> //; rewrite /= in_itv /= (@aer_contact_bottom_le dom x v dv) vc.
    by have h' := maxn v h; rewrite lerN2 in h'.
  - move: atc; rewrite /= in_itv /= => /andP[_ tc].
    exact: le_trans tc (ltW vc).
exists t; split.
- split=> // inside; have [v [vt dv]] := aer_contact_backward inside.
  by have h := low v dv; rewrite leNgt vt in h.
- move=> v; split; first exact: low.
  by move=> tv; exact: (@aer_contact_upward dom x t v dt tv).
Qed.

(** Source for [aer_contact_boundary_closed]: blueprint ct:new-boundary.
    The entrance boundary is closed. *)
Lemma aer_contact_boundary_closed : closed aer_contact_boundary.
Proof.
exact: closedI (aer_contact_closed dom) (open_closedC (open_interior D)).
Qed.

(** Source for [aer_contact_entrance_compact]: blueprint ct:new-boundary.
    The representatives over a compact spatial set form a
    compact set. *)
Theorem aer_contact_entrance_compact (E : set X) :
    compact E -> compact (aer_contact_entrance E).
Proof.
move=> ce.
have eq : aer_contact_entrance E =
    aer_contact_boundary `&` (E `*` `[a,c]).
  apply/seteqP; split; move=> [x s] [b [h _]]; split=> //; split=> //.
  by rewrite /= in_itv /=; exact: aer_contact_boundary_range b.
rewrite eq setIC; apply: compact_closedI; last exact: aer_contact_boundary_closed.
apply: compact_setX; first exact ce.
exact (@segment_compact R a c).
Qed.

(** Source for [aer_contact_entrance_nonempty]: blueprint ct:new-boundary.
    Taking representatives over a nonempty spatial set preserves
    nonemptiness. *)
Lemma aer_contact_entrance_nonempty (E : set X) :
    E !=set0 -> aer_contact_entrance E !=set0.
Proof.
move=> [x ex]; have [t [bt _]] := aer_contact_vertical x.
by exists (x,t); split=> //; split.
Qed.
End Domain.
