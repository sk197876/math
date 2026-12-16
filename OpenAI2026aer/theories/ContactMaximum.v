(** OpenAI (2026), Lemma 4.1. The maximum principle
    on a continuation set up to a finite scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP.
From OpenAI2026aer Require Import ContactCurves ContactDomain.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Maximum.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation e := (@coordinate_basis R n).
Local Notation der := (@has_real_curve_derivative R).

Variable u : Y -> line.

(** Source for [aer_contact_strict_heat]: blueprint ct:new-maximum.
    The inequality uses the scale s in place of heat time s²/2.
    Only the second derivatives along the coordinate lines enter
    the Laplacian. *)
Definition aer_contact_strict_heat (x : X) (s : R) :=
  exists (d : R) (q : 'I_n -> R),
    der (fun t => u (x,t)) s d /\ d < s * \sum_i q i /\
    forall i, exists g : R -> R,
      (forall t, der (fun h => u (x + h *: e i,s)) t (g t)) /\
      der g 0 (q i).

Variables a c S : R.
Variable D : set Y.
Variable E : set X.
Hypothesis dom : @aer_contact_domain R [the metricType R of X] a c D.
Hypothesis ce : compact E.
Hypothesis cu : continuous u.
Hypothesis reps : forall x s, D (x,s) -> exists y,
  E y /\ D (y,s) /\ u (y,s) = u (x,s).
Hypothesis heat : forall x s, D (x,s) -> s <= S -> aer_contact_strict_heat x s.

Local Lemma entrance x s :
    D (x,s) -> s <= S ->
    (forall y t, D (y,t) -> t <= S -> u (y,t) <= u (x,s)) ->
    ~ interior D (x,s).
Proof.
move=> ds bound maxu inside.
have pos : 0 < s := lt_le_trans (aer_contact_bottom_pos dom)
  (@aer_contact_bottom_le R _ _ _ _ dom x s ds).
have [r rp nearD] := (metricType_numDomainType.nbhs_mdistP
  ((x,s) : Y) D).1 inside.
have r0 : 0 < r := rp.
have [d [q [dt [ineq sp]]]] := @heat x s ds bound.
have d0 : 0 <= d.
  apply: (@aer_contact_left R _ _ _ r r0 dt)=> h /andP[hp hr].
  apply: maxu; last by lra.
  have close : mdist ((x,s) : Y) ((x,s-h) : Y) < r.
    rewrite metric_product_distanceE gt_max mdistxx r0 /=.
    change (is_true (`|s - (s-h)| < r)).
    rewrite ltr_norml; by apply/andP; split; lra.
  exact: nearD _ close.
have q0 : \sum_i q i <= 0.
  apply: sumr_le0=> i _; have [g [dg dd]] := sp i.
  apply: (@aer_contact_second R _ _ 0 _ r r0 dg dd)=> h hr.
  rewrite add0r scale0r addr0; apply: maxu=> //.
  have close : mdist ((x,s) : Y) ((x+h *: e i,s) : Y) < r.
    rewrite metric_product_distanceE gt_max mdistxx r0 andbT.
    change (is_true (inner_norm hB (x-(x+h *: e i)) < r)).
    by rewrite opprD addrA subrr add0r inner_normN inner_normZ
      euclidean_coordinate_unit_norm mulr1.
  exact: nearD _ close.
have h := lt_le_trans ineq (mulr_ge0_le0 (ltW pos) q0).
by rewrite ltNge d0 in h.
Qed.

(** Source for [aer_contact_maximum]: blueprint ct:new-maximum.
    Every value up to the artificial top S is bounded by an
    entrance value. The left derivative test covers a maximiser
    at scale S itself. *)
Theorem aer_contact_maximum x s : D (x,s) -> s <= S ->
    exists p, aer_contact_entrance D E p /\ u (x,s) <= u p.
Proof.
move=> ds bound.
pose A := (E `*` `[a,S]) `&` D.
have ca : compact A.
  apply: compact_closedI; last exact: aer_contact_closed dom.
  apply: compact_setX; first exact ce.
  exact (@segment_compact R a S).
have member y t : E y -> D (y,t) -> t <= S -> A (y,t).
  move=> ey dy lt; split=> //; split=> //.
  by rewrite /= in_itv /= (@aer_contact_bottom_le R _ _ _ _ dom y t dy) lt.
have na : A !=set0.
  have [y [ey [dy _]]] := @reps x s ds.
  by exists (y,s); exact: member.
have [[z t] [[[ez it] dz] top]] := @continuous_compact_maximum R Y A u na ca cu.
have maxu y v : D (y,v) -> v <= S -> u (y,v) <= u (z,t).
  move=> dy vs; have [w [ew [dw same]]] := @reps y v dy.
  rewrite -same; exact: top _ (member w v ew dw vs).
have ts : t <= S by move: it; rewrite /= in_itv /= => /andP[_ h].
exists (z,t); split; last exact: maxu x s ds bound.
by split; split=> //; exact: entrance dz ts maxu.
Qed.
End Maximum.
