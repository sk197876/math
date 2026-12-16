(** OpenAI (2026), Lemma 4.1. A Radon probability supported
    on the maximisers of its own continuous payoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff
  CompactSectionUniform MeasureSupport.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactProbability ContactProbabilityTests
  ContactCluster.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Cluster.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation T := (@setT X).
Local Notation M := (allard_weak_space R X).
Local Notation valm := (@radon_value R X).
Local Notation prob := (@aer_contact_probability R X).
Hypothesis cx : compact T.
Variable g : X * X -> line.
Hypothesis cg : continuous g.
Local Notation H := (@aer_contact_payoff R X g).

Local Lemma value_lt (f : X -> line) b :
    continuous f -> open [set nu : M | valm nu f < b].
Proof.
move=> cf.
have cv := allard_weak_evaluation_continuous (aer_contact_test cx cf).
apply: (@open_comp M _ (fun nu : M => valm nu f) [set t : R | t < b]).
- by move=> nu _; exact: cv.
- exact: open_lt.
Qed.

Local Lemma value_gt (f : X -> line) b :
    continuous f -> open [set nu : M | b < valm nu f].
Proof.
move=> cf.
have cv := allard_weak_evaluation_continuous (aer_contact_test cx cf).
apply: (@open_comp M _ (fun nu : M => valm nu f) [set t : R | b < t]).
- by move=> nu _; exact: cv.
- exact: open_gt.
Qed.

(** Source for [aer_contact_selfmax]: blueprint ct:new-selfmax.
    At a point of the support a strictly better competitor
    would remain better on a neighbourhood, uniformly for all
    sufficiently close probabilities. An equilibrium admitting
    that competitor and charging the neighbourhood then gives
    a contradiction. *)
Theorem aer_contact_selfmax :
    T !=set0 -> exists mu, prob mu /\
      forall x, measure_support mu x -> forall y, H mu y <= H mu x.
Proof.
move=> nx.
have [mu [pr cluster]] := @aer_contact_cluster R X cx g cg nx.
exists mu; split=> // x sx y.
rewrite leNgt; apply/negP=> gap.
pose e := (H mu y - H mu x) / 4.
have ep : 0 < e by rewrite /e; lra.
have [V [op [vx uniform]]] := @compact_sections_locally_uniform R X X
  g T x e cg cx ep.
have [f [cf [pf supp]]] := @aer_contact_positive_test R X cx mu x V
  pr sx op vx.
pose U := [set nu : M | H nu x < H mu x + e] `&`
  ([set nu : M | H mu y - e < H nu y] `&` [set nu : M | 0 < valm nu f]).
have sec := @aer_contact_section R X g cg.
have ou : open U.
  apply: openI; first exact: (@value_lt _ _ (sec x)).
  apply: openI; first exact: (@value_gt _ _ (sec y)).
  exact: (@value_gt _ _ cf).
have um : U mu by rewrite /U /=; split; [lra | split=> //; lra].
have [nu [pn [cmp [ax [ay af]]]]] :=
  cluster y U (open_nbhs_nbhs (conj ou um)).
have [t [ft le]] := cmp f cf af.
have close : H nu t <= H nu x + e.
  apply: (@aer_contact_average_bound R X cx nu _ _ e pn (sec t) (sec x)).
  move=> z; have h := uniform t z (supp _ ft) I.
  rewrite ltr_norml in h; have [_ ht] := andP h; by lra.
change (is_true (H nu x < H mu x + e)) in ax.
change (is_true (H mu y - e < H nu y)) in ay.
change (is_true (H nu y <= H nu t)) in le.
rewrite /e in ax ay close; by lra.
Qed.
End Cluster.
