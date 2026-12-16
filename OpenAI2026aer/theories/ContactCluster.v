(** OpenAI (2026), Lemma 4.1. Simultaneous approximation
    of payoffs on all finite subsets of the contact set. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactProbability ContactSimplex ContactFinite.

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

(** Source for [aer_contact_payoff]: blueprint ct:new-selfmax.
    The second variable is the point at which the payoff is
    evaluated. The first is integrated against the probability. *)
Definition aer_contact_payoff (mu : M) (x : X) :=
  valm mu (fun z => g (z,x)).

(** Source for [aer_contact_section]: blueprint ct:new-selfmax.
    A fixed second argument gives a continuous test. *)
Lemma aer_contact_section x : continuous (fun z => g (z,x)).
Proof.
have c : continuous (fun z : X => (z,x)).
  apply: topological_pair_continuous; last exact: cst_continuous.
  by move=> z; exact: cvg_id.
move=> z; exact (@continuous_comp X (X * X)%type line
  (fun t => (t,x)) g z (c z) (@cg (z,x))).
Qed.

Local Notation H := aer_contact_payoff.

(** Source for [aer_contact_comparison]: blueprint ct:new-selfmax.
    Every continuous test of positive integral detects a point
    with payoff at least that of y. *)
Definition aer_contact_comparison (y : X) (mu : M) :=
  forall f : X -> line, continuous f -> 0 < valm mu f ->
    exists x, 0 < f x /\ H mu y <= H mu x.

Hypothesis nx : T !=set0.

Local Lemma finite_comparison (s : seq X) :
    exists mu, prob mu /\ forall y, y \in s -> aer_contact_comparison y mu.
Proof.
have [a _] := nx.
pose z (i : 'I_(size s).+1) := nth a (a :: s) i.
pose G i j := g (z j, z i).
have [p [[pos one] maxp]] := @aer_contact_finite R (size s)
  (fun _ => 0) G.
have [mu [pr repr]] := @aer_contact_finite_probability R X cx
  (size s).+1 z p pos one.
exists mu; split=> // y hy f cf hf.
have hy' : y \in (a :: s) by rewrite inE hy orbT.
have idx : (index y (a :: s) < size (a :: s))%N by rewrite index_mem.
pose j : 'I_(size s).+1 := Ordinal idx.
have yj : z j = y by rewrite /z /j; exact: nth_index hy'.
have good i : 0 < p i -> H mu y <= H mu (z i).
  move=> hi.
  have h := maxp i hi j.
  rewrite !add0r /G yj in h.
  by rewrite /H (repr _ (@aer_contact_section y))
    (repr _ (@aer_contact_section (z i))).
apply: contrapT=> bad.
have le : valm mu f <= 0.
  rewrite (repr f cf); apply: sumr_le0=> i _.
  case: (ltP 0 (p i))=> hi.
  - apply: mulr_le0_ge0; last exact: pos.
    rewrite leNgt; apply/negP=> h.
    by apply: bad; exists (z i); split=> //; exact: good.
  - have h0 : p i = 0 by apply/le_anti; rewrite hi pos.
    by rewrite h0 mulr0.
by rewrite leNgt hf in le.
Qed.

(** Source for [aer_contact_cluster]: blueprint ct:new-selfmax.
    Direct the finite subsets by inclusion. Every weak neighbourhood
    of the cluster point contains a finite equilibrium in which
    the specified competitor y was available. *)
Theorem aer_contact_cluster :
    exists mu, prob mu /\ forall y (U : set M), nbhs mu U ->
      exists nu, prob nu /\ aer_contact_comparison y nu /\ U nu.
Proof.
pose E (s : seq X) := [set mu : M | prob mu /\
  forall y, y \in s -> aer_contact_comparison y mu].
pose F := filter_from (@setT (seq X)) E.
have ff : Filter F.
  apply: filter_from_filter; first by exists [::].
  move=> s t _ _; exists (s ++ t)=> // mu [pr h]; split; split=> // y hy.
  - by apply: h; rewrite mem_cat hy.
  - by apply: h; rewrite mem_cat hy orbT.
have pf : ProperFilter F.
  apply: filter_from_proper ff _=> s _; exact: finite_comparison.
have fp : F prob by exists ([::] : seq X)=> // mu [pr _].
have [mu [pr cluster]] := (@aer_contact_probability_compact R X cx)
  F pf fp.
exists mu; split=> // y U hu.
have ey : F (E [:: y]) by exists [:: y].
have [nu [[pn h] un]] := cluster _ _ ey hu.
by exists nu; split=> //; split=> //; exact: h y (mem_head _ _).
Qed.
End Cluster.
