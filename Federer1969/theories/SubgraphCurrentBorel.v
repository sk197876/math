(** Federer (1969), 4.5.9(2), p. 487: lambda, mu and F are Borel
    functions.  Federer: "Regarding lambda we note that lambda(x) >= t in
    R if and only if lim j^n L^n[B(x, 1/j) cap {z : f(z) < t - 1/i}] = 0
    for every positive integer i."  Here, for real b, lambda(x) > b if
    and only if some rational q > b is a lower threshold of 2.9.12 at x,
    that is, {z : f(z) < q} has L^n density zero at x; the density zero
    loci are Borel by [subgraph_current_zero_density_borel].  The same
    argument applies to mu with the upper thresholds, and F = (lambda +
    mu)/2 is treated through the rational rays of 2.3.2(2), p. 73.
    These results hold for every real function f on R^n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From mathcomp Require Import ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions CenteredBallRelations
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic
  MeasureSetDensity MeasureApproximateOrderLimits ExtendedRealBounds
  ExtendedRealPartial BorelFunctionUP TopologicalBorel
  ExtendedRealOrderTopology StructureBorelOrderCriterion
  SubgraphCurrentHead SubgraphCurrentZeroDensity SubgraphCurrentLevels.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SubgraphCurrentBorel.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation d q := ((ratr q : R)%:E).
Local Notation zero A a :=
  (partial_function_graph (measure_set_density Leb V A) a 0).

(** Source for [subgraph_current_zero_density_mono]: a subset of a set
    of L^n density zero at a has density zero at a (2.9.12, p. 158);
    used for the monotonicity of the thresholds in the proof of
    Federer 4.5.9(2), p. 487.  Supplied proof detail. *)
Lemma subgraph_current_zero_density_mono (A B : set Z) (a : Z) :
  A `<=` B -> zero B a -> zero A a.
Proof.
rewrite !subgraph_current_zero_density_bounds=> hAB h i.
have [j hj] := h i; exists j=> r s hr hrs hsd.
apply: le_trans (hj r s hr hrs hsd).
apply: (measure_mono (euclidean_lebesgue_is_measure R n)).
by move=> z [hz hzr]; split=> //; apply: hAB.
Qed.

Variable f : R_n R n -> R.
Local Notation fE := (subgraph_current_function f).
Local Notation lam := (subgraph_current_lower f).
Local Notation mu := (subgraph_current_upper f).
Local Notation low x := (measure_approximate_lower_thresholds Leb V fE x).
Local Notation upp x := (measure_approximate_upper_thresholds Leb V fE x).

(** Source for [subgraph_current_lower_threshold_mono]: if t is a lower
    threshold at x (the set {z : f(z) < t} has density zero at x) and
    s <= t, then so is s; proof of Federer 4.5.9(2), p. 487.
    Supplied proof detail. *)
Lemma subgraph_current_lower_threshold_mono (x : Z) (s t : \bar R) :
  s <= t -> low x t -> low x s.
Proof.
move=> hst; apply: subgraph_current_zero_density_mono=> z hz [y [hy hty]].
by apply: hz; exists y; split=> //; apply: le_trans hty.
Qed.

(** Source for [subgraph_current_upper_threshold_mono]: the dual of
    [subgraph_current_lower_threshold_mono] for mu, proof of Federer
    4.5.9(2), p. 487.  Supplied proof detail. *)
Lemma subgraph_current_upper_threshold_mono (x : Z) (s t : \bar R) :
  s <= t -> upp x s -> upp x t.
Proof.
move=> hst; apply: subgraph_current_zero_density_mono=> z hz [y [hy hyt]].
by apply: hz; exists y; split=> //; apply: le_trans hst.
Qed.

(** Source for [subgraph_current_lower_superlevel]: lambda(x) > b if and
    only if some rational q > b is a lower threshold at x; the form of
    "lambda(x) >= t if and only if ..." used in the proof of Federer
    4.5.9(2), p. 487.  Supplied proof detail. *)
Lemma subgraph_current_lower_superlevel (b : R) :
  [set x | b%:E < lam x] =
  \bigcup_(q in [set q : rat | b%:E < d q]) [set x | low x (d q)].
Proof.
have hd := @extended_rationals_order_dense R.
apply/seteqP; split=> x /=.
- rewrite /subgraph_current_lower /measure_approximate_lower_limit=> hx.
  have [t ht hbt] : exists2 t, low x t & b%:E < t.
    apply: contrapT=> hno; move: hx; apply/negP; rewrite -leNgt.
    apply: extended_real_sup_least=> t ht; rewrite leNgt; apply/negP.
    by move=> hbt; apply: hno; exists t.
  have [q [hbq hqt]] := hd _ _ hbt; exists q=> //.
  exact: subgraph_current_lower_threshold_mono (ltW hqt) ht.
- move=> [q /= hbq hq]; apply: lt_le_trans hbq _.
  exact: extended_real_sup_upper.
Qed.

(** Source for [subgraph_current_upper_sublevel]: mu(x) < b if and only
    if some rational q < b is an upper threshold at x; the argument for
    mu in the proof of Federer 4.5.9(2), p. 487.  Supplied proof
    detail. *)
Lemma subgraph_current_upper_sublevel (b : R) :
  [set x | mu x < b%:E] =
  \bigcup_(q in [set q : rat | d q < b%:E]) [set x | upp x (d q)].
Proof.
have hd := @extended_rationals_order_dense R.
apply/seteqP; split=> x /=.
- rewrite /subgraph_current_upper /measure_approximate_upper_limit=> hx.
  have [t ht htb] : exists2 t, upp x t & t < b%:E.
    apply: contrapT=> hno; move: hx; apply/negP; rewrite -leNgt.
    apply: extended_real_inf_greatest=> t ht; rewrite leNgt; apply/negP.
    by move=> htb; apply: hno; exists t.
  have [q [htq hqb]] := hd _ _ htb; exists q=> //.
  exact: subgraph_current_upper_threshold_mono (ltW htq) ht.
- move=> [q /= hqb hq]; apply: le_lt_trans _ hqb.
  exact: extended_real_inf_lower.
Qed.

(** Source for [subgraph_current_lower_superlevel_borel]: the strict
    superlevel sets of lambda are Borel, Federer 4.5.9(2), p. 487.
    Supplied proof detail. *)
Lemma subgraph_current_lower_superlevel_borel (b : R) :
  borel_set [set x | b%:E < lam x].
Proof.
rewrite subgraph_current_lower_superlevel.
apply: borel_set_countable_union; first exact: countableP.
move=> q _; exact: subgraph_current_zero_density_borel.
Qed.

(** Source for [subgraph_current_upper_sublevel_borel]: the strict
    sublevel sets of mu are Borel, Federer 4.5.9(2), p. 487.  Supplied
    proof detail. *)
Lemma subgraph_current_upper_sublevel_borel (b : R) :
  borel_set [set x | mu x < b%:E].
Proof.
rewrite subgraph_current_upper_sublevel.
apply: borel_set_countable_union; first exact: countableP.
move=> q _; exact: subgraph_current_zero_density_borel.
Qed.

(** Source for [subgraph_current_lower_borel]: "lambda ... [is a] Borel
    function", Federer 4.5.9(2), p. 487, by the strict superlevel
    criterion (2.3.2(2), p. 73).  Formalisation for every real f. *)
Theorem subgraph_current_lower_borel :
  is_borel_function (lam : Z -> extended_real_line R).
Proof.
apply: structure_borel_from_strict_superlevels.
exact: subgraph_current_lower_superlevel_borel.
Qed.

(** Source for [subgraph_current_upper_borel]: "mu ... [is a] Borel
    function", Federer 4.5.9(2), p. 487.  Formalisation for every
    real f. *)
Theorem subgraph_current_upper_borel :
  is_borel_function (mu : Z -> extended_real_line R).
Proof.
apply: structure_borel_from_strict_superlevels.
apply: subgraph_current_superlevels.
exact: subgraph_current_upper_sublevel_borel.
Qed.

End SubgraphCurrentBorel.
