(** OpenAI (2026), Lemma 4.1. Stability of the contact
    inequalities under simultaneous passage to the weak limit
    and extension of the interval of scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  CompactSupportFunctionUP CompactMetricSeparability SubtypeCompactHausdorff
  CompactSectionUniform MeasureSupport RadonSupport TopologicalProductMaps
  CompactSupportUniformBound.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactProbability ContactProbabilityTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Stability.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Local Notation T := (@setT X).
Local Notation M := (allard_weak_space R X).
Local Notation valm := (@radon_value R X).
Local Notation prob := (@aer_contact_probability R X).
Hypothesis cx : compact T.


(** Source for [aer_contact_test_point]: blueprint ct:new-selfmax.
    A continuous test of positive integral must be positive
    somewhere in the support. *)
Lemma aer_contact_test_point (mu : M) (f : X -> line) :
    prob mu -> continuous f -> 0 < valm mu f ->
    exists x, measure_support mu x /\ 0 < f x.
Proof.
move=> [hm [hr _]] cf pf.
have tf := aer_contact_test cx cf.
have [b [b0 bound]] := compact_support_uniform_bound tf.
apply: contrapT=> bad.
have outside x : ~ (~` measure_support mu) x -> f x <= 0.
  move=> hn; rewrite leNgt; apply/negP=> h; apply: bad.
  by exists x; split=> //; exact: contrapT hn.
have upper x : f x <= b := le_trans (ler_norm _) (bound x).
have le := @radon_value_le_measure R X mu hm hr f (~` measure_support mu)
  b tf (radon_open_measurable hr
    (closed_openC (@measure_support_closed R X mu)))
  b0 upper outside.
by rewrite (radon_support_complement_null hm hr) mule0 lee_fin leNgt pf in le.
Qed.

Variable g : R -> X * X -> line.
Hypothesis cg : forall r, continuous (g r).
Let H mu r x := valm mu (fun z => g r (z,x)).

Local Lemma receive (mu : M) x r :
    prob mu -> measure_support mu x -> H mu r x < 0 ->
    exists (e : R) (U : set M), 0 < e /\ nbhs mu U /\
      forall nu, prob nu -> U nu ->
        exists y, measure_support nu y /\ H nu r y < - e.
Proof.
move=> pr sx gap.
pose e := - H mu r x / 4.
have ep : 0 < e by rewrite /e; lra.
have [V [op [vx unif]]] := @compact_sections_locally_uniform R X X
  (g r) T x e (@cg r) cx ep.
have [f [cf [pf supp]]] := @aer_contact_positive_test R X cx mu x V
  pr sx op vx.
have sec y : continuous (fun z => g r (z,y)).
  have c : continuous (fun z : X => (z,y)).
    apply: topological_pair_continuous; last exact: cst_continuous.
    by move=> z; exact: cvg_id.
  move=> z; exact (@continuous_comp X (X * X)%type line
    (fun t => (t,y)) (g r) z (c z) (@cg r (z,y))).
pose U := [set nu : M | H nu r x < H mu r x + e] `&`
  [set nu : M | 0 < valm nu f].
have ou : open U.
  apply: openI.
  - apply: (@open_comp M _ (fun nu : M => H nu r x)
      [set t : R | t < H mu r x + e]); last exact: open_lt.
    move=> nu _; exact: allard_weak_evaluation_continuous
      (aer_contact_test cx (sec x)) nu.
  - apply: (@open_comp M _ (fun nu : M => valm nu f)
      [set t : R | 0 < t]); last exact: open_gt.
    move=> nu _; exact: allard_weak_evaluation_continuous
      (aer_contact_test cx cf) nu.
exists e,U; split=> //; split.
- apply: open_nbhs_nbhs; split=> //; split=> //.
  change (is_true (H mu r x < H mu r x + e)); by lra.
move=> nu pn [hn fn].
have [y [sy fy]] := @aer_contact_test_point nu f pn cf fn.
have le : H nu r y <= H nu r x + e.
  apply: (@aer_contact_average_bound R X cx nu _ _ e pn (sec y) (sec x)).
  move=> z; have h := unif y z (supp _ fy) I.
  rewrite ltr_norml in h; have [_ ht] := andP h; by lra.
change (is_true (H nu r x < H mu r x + e)) in hn.
exists y; split=> //; rewrite /e in hn le *; by lra.
Qed.

(** Source for [aer_contact_stability]: blueprint ct:contact.
    It suffices to obtain the signs with arbitrarily small
    uniform errors on each bounded interval of scale increments. *)
Theorem aer_contact_stability :
    (forall C e : R, 0 <= C -> 0 < e ->
      exists mu, prob mu /\ forall x, measure_support mu x ->
        forall r, 0 <= r <= C -> -e <= H mu r x) ->
    exists mu, prob mu /\ forall x, measure_support mu x ->
      forall r, 0 <= r -> 0 <= H mu r x.
Proof.
move=> approx.
pose D := [set p : R * R | 0 <= p.1 /\ 0 < p.2].
pose A (p : R * R) := [set mu : M | prob mu /\
  forall x, measure_support mu x -> forall r,
    0 <= r <= p.1 -> - p.2 <= H mu r x].
pose F := filter_from D A.
have ff : Filter F.
  apply: filter_from_filter; first by exists (0,1); split.
  move=> [a b] [c d] [ha hb] [hc hd].
  exists (Num.max a c, Num.min b d).
  - by split; rewrite /= ?le_max ?lt_min ?ha ?hb ?hd.
  - move=> nu [pn h]; split; split=> // x sx r hr.
    + have h' : 0 <= r <= Num.max a c.
        by rewrite le_max (andP hr).1 (andP hr).2.
      apply: le_trans _ (h x sx r h'); by rewrite /= lerN2 ge_min lexx.
    + have h' : 0 <= r <= Num.max a c.
        by rewrite le_max (andP hr).1 (andP hr).2 orbT.
      apply: le_trans _ (h x sx r h'); by rewrite /= lerN2 ge_min lexx orbT.
have pf : ProperFilter F.
  have ne : forall p, D p -> A p !=set0.
    move=> [a b] [ha hb]; exact: approx a b ha hb.
  exact: filter_from_proper ff ne.
have fp : F prob by exists (0,1); [split | move=> mu [pr _]].
have [mu [pm cluster]] := (@aer_contact_probability_compact R X cx) F pf fp.
exists mu; split=> // x sx r r0.
rewrite leNgt; apply/negP=> gap.
have [e [U [ep [hu take]]]] := @receive mu x r pm sx gap.
have fa : F (A (r,e)) by exists (r,e); first split.
have [nu [[pn h] un]] := cluster _ _ fa hu.
have [y [sy hy]] := take _ pn un.
have rr : 0 <= r <= r by rewrite r0 lexx.
have ge := h y sy r rr.
by rewrite leNgt hy in ge.
Qed.
End Stability.
