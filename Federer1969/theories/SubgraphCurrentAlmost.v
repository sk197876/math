(** Federer (1969), 4.5.9, p. 482: "lambda, mu, F, G, S, C, E are
    uniquely determined by T (because f is L^n almost determined by
    T)".  This file proves the part concerning f: if f and g agree
    L^n almost everywhere, then their approximate lower and upper
    limits agree everywhere, hence so do F, G, C and E.  The thresholds
    of 2.9.12 change only by subsets of the null set {f <> g}, which
    have density zero (2.9.12; library lemmas for 3.1.3, p. 213).
    Supplied proof details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions CenteredBallRelations
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasureUP MeasureBasic MeasureSetDensity MeasureApproximateOrderLimits
  ExtendedRealBounds
  MetricClosedBalls EuclideanNoncenteredVitali EuclideanClosedBallVolume
  EuclideanZeroDensityUnion CenteredNullSetDensity SubgraphCurrentHead
  SubgraphCurrentZeroDensity SubgraphCurrentBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SubgraphCurrentAlmost.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation zero A a :=
  (partial_function_graph (measure_set_density Leb V A) a 0).
Variables f g : R_n R n -> R.
Hypothesis hfg : Leb (~` [set x | f x = g x]) = 0.

(** Source for [subgraph_current_almost_transfer]: if f = g L^n almost
    everywhere and {z : f(z) notin A} has density zero at a, so has
    {z : g(z) notin A}; Federer 4.5.9, p. 482 ("f is L^n almost
    determined"), with 2.9.12, p. 158.  Supplied proof detail. *)
Lemma subgraph_current_almost_transfer (A : set (\bar R)) (a : Z) :
  zero (~` ((fun z : Z => (f z)%:E) @^-1` A)) a ->
  zero (~` ((fun z : Z => (g z)%:E) @^-1` A)) a.
Proof.
move=> h.
apply: (@subgraph_current_zero_density_mono R n _
  (~` ((fun z : Z => (f z)%:E) @^-1` A) `|` ~` [set x | f x = g x])).
  move=> z hz; have [e|e] := pselect (f z = g z); last by right.
  by left; rewrite /= e.
apply: euclidean_zero_density_union h _.
apply: (@centered_null_set_density_zero R _ Leb _ a
  (euclidean_lebesgue_is_measure R n)) hfg.
move=> x r hr; split; first exact: euclidean_closed_ball_positive.
by rewrite (euclidean_closed_ball_normalized_volume x (ltW hr)) fin_numE.
Qed.

End SubgraphCurrentAlmost.

Section SubgraphCurrentAlmostDetermined.
Variable R : realType.
Variable n : nat.
Local Notation Leb := (@euclidean_lebesgue_measure R n).

(** Source for [subgraph_current_almost_limits]: lambda and mu depend
    only on the L^n almost equality class of f, Federer 4.5.9, p. 482
    ("f is L^n almost determined by T").  Supplied proof detail. *)
Lemma subgraph_current_almost_limits (f g : R_n R n -> R) :
  Leb (~` [set x | f x = g x]) = 0 ->
  subgraph_current_lower f = subgraph_current_lower g /\
  subgraph_current_upper f = subgraph_current_upper g.
Proof.
move=> hfg.
have hgf : Leb (~` [set x | g x = f x]) = 0.
  by rewrite (_ : [set x | g x = f x] = [set x | f x = g x]) //;
    apply/seteqP; split=> x /= ->.
split; apply: funext=> x.
- rewrite /subgraph_current_lower /measure_approximate_lower_limit.
  congr extended_real_sup; apply/seteqP; split=> t.
    have := subgraph_current_almost_transfer hfg
      (A := [set y | t <= y]) (a := x).
    by rewrite -!partial_function_total_preimage.
  have := subgraph_current_almost_transfer hgf
    (A := [set y | t <= y]) (a := x).
  by rewrite -!partial_function_total_preimage.
- rewrite /subgraph_current_upper /measure_approximate_upper_limit.
  congr extended_real_inf; apply/seteqP; split=> t.
    have := subgraph_current_almost_transfer hfg
      (A := [set y | y <= t]) (a := x).
    by rewrite -!partial_function_total_preimage.
  have := subgraph_current_almost_transfer hgf
    (A := [set y | y <= t]) (a := x).
  by rewrite -!partial_function_total_preimage.
Qed.

(** Source for [subgraph_current_almost_determined]: "lambda, mu, F,
    G, ..., C, E are uniquely determined by T (because f is L^n almost
    determined by T)", Federer 4.5.9, p. 482: they depend only on the
    L^n almost equality class of f.  Formalisation of the part not
    involving T and S. *)
Theorem subgraph_current_almost_determined (f g : R_n R n -> R) :
  Leb (~` [set x | f x = g x]) = 0 ->
  [/\ subgraph_current_lower f = subgraph_current_lower g,
    subgraph_current_upper f = subgraph_current_upper g,
    subgraph_current_mean f = subgraph_current_mean g,
    subgraph_current_region f = subgraph_current_region g &
    subgraph_current_core f = subgraph_current_core g /\
    subgraph_current_jump f = subgraph_current_jump g].
Proof.
move=> /subgraph_current_almost_limits [hl hm].
have hgr : subgraph_current_mean_graph f = subgraph_current_mean_graph g.
  by rewrite /subgraph_current_mean_graph hl hm.
split=> //.
- rewrite /subgraph_current_mean.
  move: (@subgraph_current_mean_single R n f)
    (@subgraph_current_mean_single R n g); rewrite hgr=> h1 h2.
  by rewrite (Prop_irrelevance h1 h2).
- by rewrite /subgraph_current_region hm.
by rewrite /subgraph_current_core /subgraph_current_jump hl hm.
Qed.

End SubgraphCurrentAlmostDetermined.
