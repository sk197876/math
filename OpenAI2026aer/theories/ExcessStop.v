(** OpenAI (2026), Lemma 5.1. The threshold test on that boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct
  CompactFactorClosedProjection.
From OpenAI2026aer Require Import ContactCell ContactDomain ExcessStrip.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessStop.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation Y := (metric_product X [the metricType R of line]).
Variables a c d : R.
Variable W : Y -> line.
Local Notation D := (@aer_excess_strip R X a c d W).
Local Notation K := (@aer_contact_boundary R X D).
Local Notation hit := (@aer_excess_hit R X a c d W).
Hypotheses (cw : continuous W) (ap : 0 < a) (ac : a < c)
  (top : forall x, W (x,c) < d).

(** Source for [aer_excess_strip_test]: blueprint eq:ex:threshold-control.
    Include the scale at which the continuation starts by
    passage to the limit from larger scales. *)
Lemma aer_excess_strip_test x s :
    D (x,s) -> forall v, s <= v <= c -> W (x,v) <= d.
Proof.
move=> [lo test] v /andP[sv vc].
case: (eqVneq v c)=> eqn; first by rewrite eqn; exact (ltW (top _)).
have vc' : v < c by rewrite lt_neqAle eqn.
rewrite leNgt; apply/negP=> high.
have cp : continuous (fun u : line => ((x,u) : Y)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> u; exact: cvg_id.
have cv : continuous (fun u : line => W (x,u)).
  move=> u; exact (@continuous_comp line Y line _ _ u (cp u) (@cw _)).
have nb : nbhs (v : line) [set t | d < W (x,t)].
  apply: (cv v [set w | d < w]).
  by apply: open_nbhs_nbhs; split; first exact: open_gt.
have [r pos near] := (metricType_numDomainType.nbhs_mdistP (v : line) _).1 nb.
pose h := Num.min (r/2) ((c-v)/2).
have rp : 0 < r := pos.
have hp : 0 < h by rewrite lt_min; apply/andP; split; lra.
have hr : h < r by rewrite /h gt_min; apply/orP; left; lra.
have small : h <= (c-v)/2 by rewrite /h ge_min lexx orbT.
have hc : v+h <= c by lra.
have dist : `|v-(v+h)| < r by rewrite ltr_norml; apply/andP; split; lra.
have low := test (v+h) (introT andP (conj (ltac:(by lra) : s < v+h) hc)).
have gt : d < W (x,v+h) := near (v+h) dist.
by rewrite ltNge low in gt.
Qed.

(** Source for [aer_excess_threshold]: blueprint ex:bottom.
    The actual contact scale need not be a threshold scale.
    The test at every intermediate scale is retained. *)
Theorem aer_excess_threshold x s :
    K (x,s) ->
    [ /\ a <= s <= c, forall v, s <= v <= c -> W (x,v) <= d &
      if pselect (hit (x,s)) then
        exists t, s <= t < c /\ W (x,t) = d
      else s = a ].
Proof.
move=> bd.
have dom := @aer_excess_strip_domain R X a c d W cw ap ac.
have scale := @aer_contact_boundary_range R X a c D dom x s bd.
have low := @aer_excess_strip_test x s bd.1.
split=> //; case: pselect=> h.
- have [t [/andP[at0 tc] [st big]]] := h.
  have le := low t (introT andP (conj st tc)).
  have eqn : W (x,t) = d by apply/eqP; rewrite eq_le le big.
  have ne : t != c by apply/eqP=> eq; rewrite eq in big; have := top x; rewrite ltNge big.
  exists t; by split=> //; rewrite st lt_neqAle ne tc.
exact (@aer_excess_strip_bottom R X a c d W cw x s bd h).
Qed.

(** Source for [aer_excess_threshold_event]: blueprint
    ex:new-bottom-setting. The projection in the definition
    of the threshold event is compact on representatives. *)
Theorem aer_excess_threshold_event (E : set X) :
    compact E -> compact (@aer_contact_entrance R X D E `&` hit).
Proof.
move=> ce.
have dom := @aer_excess_strip_domain R X a c d W cw ap ac.
exact (compact_closedI (@aer_contact_entrance_compact R X a c D dom E ce)
  (@aer_excess_hit_closed R X a c d W cw)).
Qed.
End ExcessStop.
