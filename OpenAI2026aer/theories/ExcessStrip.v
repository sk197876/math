(** OpenAI (2026), Lemma 5.1. The continuous stopping boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct
  CompactFactorClosedProjection.
From OpenAI2026aer Require Import ContactCell ContactDomain.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessStrip.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation Y := (metric_product X [the metricType R of line]).
Variables a c d : R.
Variable W : Y -> line.

(** Source for [aer_excess_strip]: blueprint ex:new-bottom-setting.
    The definition uses strict inequality in the scale.
    Continuity gives the test at the current scale also. *)
Definition aer_excess_strip : set Y :=
  [set p | a <= p.2 /\ forall t, p.2 < t <= c -> W (p.1,t) <= d].
Local Notation D := aer_excess_strip.
Local Notation K := (@aer_contact_boundary R X D).

(** Source for [aer_excess_hit]: blueprint ex:new-bottom-setting.
    On the boundary this is the event of threshold equality. *)
Definition aer_excess_hit : set Y :=
  [set p | exists t, a <= t <= c /\ p.2 <= t /\ d <= W (p.1,t)].

Hypothesis cw : continuous W.
Let time := @second_projection_continuous X line.
Let space := @first_projection_continuous X line.

(** Source for [aer_excess_strip_closed]: blueprint ex:new-bottom-setting. *)
Lemma aer_excess_strip_closed : closed D.
Proof.
have eq : D = [set p : Y | a <= p.2] `&`
    \bigcap_(t in [set t : line | t <= c])
      ([set p : Y | t <= p.2] `|` [set p : Y | W (p.1,t) <= d]).
  apply/seteqP; split=> [[x s] [h tests]|[x s] [h tests]]; split=> //.
  - move=> t tc; case: (leP t s)=> st; first by left.
    right; exact (tests _ (introT andP (conj st tc))).
  move=> t /andP[st tc]; have [hi|ok] := tests t tc; last exact ok.
  by move: hi; rewrite /= leNgt st.
rewrite eq; apply: closedI.
- exact ((@continuous_closedP Y line _).1 time _ (@closed_ge R a)).
apply: closed_bigI=> t _; apply: closedU.
- exact ((@continuous_closedP Y line _).1 time _ (@closed_ge R t)).
have cp : continuous (fun p : Y => ((p.1,t) : Y)).
  apply: topological_pair_continuous; [exact space|exact: cst_continuous].
have ct : continuous (fun p : Y => W (p.1,t)).
  move=> p; exact (@continuous_comp Y Y line _ _ p (cp p) (@cw _)).
exact ((@continuous_closedP Y line _).1 ct _ (@closed_le R d)).
Qed.

Hypotheses (ap : 0 < a) (ac : a < c).

(** Source for [aer_excess_strip_domain]: blueprint ex:new-bottom-setting. *)
Theorem aer_excess_strip_domain : @aer_contact_domain R X a c D.
Proof.
constructor=> //; first exact aer_excess_strip_closed.
- by move=> x s [h _].
- move=> x s u [h tests] su.
  split; first exact (le_trans h su).
  move=> t /andP[ut tc].
  exact (tests t (introT andP (conj (le_lt_trans su ut) tc))).
move=> x s cs; split; first exact (le_trans (ltW ac) cs).
by move=> t /andP[st tc]; have := le_trans tc cs; rewrite leNgt st.
Qed.

(** Source for [aer_excess_hit_closed]: blueprint ex:new-bottom-setting.
    Project a closed subset along a compact interval. *)
Lemma aer_excess_hit_closed : closed aer_excess_hit.
Proof.
pose G := [set p : line * Y | 0 <= p.1-p.2.2] `&`
  [set p : line * Y | d <= W (p.2.1,p.1)].
have eq : aer_excess_hit =
    [set p | exists t, `[a,c] t /\ G (t,p)].
  apply/seteqP; split=> p [t [range [st large]]]; exists t.
  - by split; [rewrite /= in_itv|split=> //; rewrite /= subr_ge0].
  by split; [move: range; rewrite /= in_itv|split=> //; move: st; rewrite /= subr_ge0].
have cf := @first_projection_continuous line Y.
have cs := @second_projection_continuous line Y.
have ct : continuous (fun p : line * Y => p.2.2).
  move=> p; exact (@continuous_comp _ _ _ _ _ p (cs p) (@time p.2)).
have cx : continuous (fun p : line * Y => p.2.1).
  move=> p; exact (@continuous_comp _ _ _ _ _ p (cs p) (@space p.2)).
have cm : continuous (fun p : line * Y => (p.1-p.2.2 : line)).
  move=> p; exact (@continuousB R line _ _ _ p (cf p) (ct p)).
have pair : continuous (fun p : line * Y => ((p.2.1,p.1) : Y)).
  exact (topological_pair_continuous cx cf).
have cost : continuous (fun p : line * Y => W (p.2.1,p.1)).
  move=> p; exact (@continuous_comp _ Y _ _ _ p (pair p) (@cw _)).
rewrite eq; apply: (@compact_factor_closed_projection line Y _ G
  (@segment_compact R a c)); apply: closedI.
- exact ((@continuous_closedP _ line _).1 cm _ (@closed_ge R 0)).
exact ((@continuous_closedP _ line _).1 cost _ (@closed_ge R d)).
Qed.

(** Source for [aer_excess_strip_bottom]: blueprint ex:new-bottom-setting.
    A boundary point without a hit lies on the bottom,
    irrespective of the presence of vertical sides. *)
Theorem aer_excess_strip_bottom x s : K (x,s) -> ~ aer_excess_hit (x,s) -> s = a.
Proof.
move=> [[lo _] out] no.
case: (eqVneq s a)=> // ne.
have sa : a < s by rewrite lt_neqAle eq_sym ne.
exfalso; apply: out.
have up : nbhs ((x,s) : Y) [set p | a < p.2].
  apply: (@time (x,s) [set r | a < r]).
  by apply: open_nbhs_nbhs; split; first exact: open_gt.
have op := open_nbhs_nbhs (conj (closed_openC aer_excess_hit_closed) no).
apply: filterS (filterI up op)=> p [gt miss].
split; first exact (ltW gt).
move=> t /andP[st tc]; rewrite leNgt; apply/negP=> g.
apply: miss; exists t; split; first by rewrite (ltW (lt_trans gt st)) tc.
by split; [exact (ltW st)|exact (ltW g)].
Qed.
End ExcessStrip.
