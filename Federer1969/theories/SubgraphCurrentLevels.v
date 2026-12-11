(** Federer (1969), 4.5.9(2), p. 487: supporting order lemmas for the
    proof that lambda, mu, F are Borel functions.  For a function g
    from a topological space to the extended real line: Borel strict
    superlevel sets give Borel strict sublevel sets and conversely
    (rational rays, 2.3.2(2), p. 73), and then the loci where g = oo
    and g = -oo are Borel.  Supplied proof details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import BorelFunctionUP TopologicalBorel
  CountableOrderIntervals ExtendedRealOrderTopology
  StructureBorelOrderCriterion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SubgraphCurrentLevels.
Variable R : realType.
Variable P : topologicalType.
Variable g : P -> \bar R.
Local Notation d q := ((ratr q : R)%:E).

(** Source for [subgraph_current_sublevels]: strict superlevel sets
    Borel imply strict sublevel sets Borel; used for lambda in the
    proof of Federer 4.5.9(2), p. 487, by the rational rays of 2.3.2(2),
    p. 73.  Supplied proof detail. *)
Lemma subgraph_current_sublevels :
  (forall b : R, borel_set [set x | b%:E < g x]) ->
  forall b : R, borel_set [set x | g x < b%:E].
Proof.
move=> hsup b; have hd := @extended_rationals_order_dense R.
have -> : [set x | g x < b%:E] =
    \bigcup_(q in [set q : rat | d q < b%:E]) ~` [set x | d q < g x].
  apply/seteqP; split=> x /=.
  - move=> hx; have [q [hxq hqb]] := hd _ _ hx; exists q=> //=.
    by apply/negP; rewrite -leNgt ltW.
  - by move=> [q /= hqb /negP]; rewrite -leNgt=> /le_lt_trans; apply.
apply: borel_set_countable_union; first exact: countableP.
by move=> q _; apply: borel_set_complement.
Qed.

(** Source for [subgraph_current_superlevels]: strict sublevel sets
    Borel imply strict superlevel sets Borel; used for mu in the proof
    of Federer 4.5.9(2), p. 487 (2.3.2(2), p. 73).  Supplied proof
    detail. *)
Lemma subgraph_current_superlevels :
  (forall b : R, borel_set [set x | g x < b%:E]) ->
  forall b : R, borel_set [set x | b%:E < g x].
Proof.
move=> hsub b; have hd := @extended_rationals_order_dense R.
have -> : [set x | b%:E < g x] =
    \bigcup_(q in [set q : rat | b%:E < d q]) ~` [set x | g x < d q].
  apply/seteqP; split=> x /=.
  - move=> hx; have [q [hbq hqx]] := hd _ _ hx; exists q=> //=.
    by apply/negP; rewrite -leNgt ltW.
  - by move=> [q /= hbq /negP]; rewrite -leNgt; apply: lt_le_trans.
apply: borel_set_countable_union; first exact: countableP.
by move=> q _; apply: borel_set_complement.
Qed.

(** Source for [subgraph_current_infinite_loci]: the sets {g = oo}
    and {g = -oo} are Borel when the strict superlevel sets of g are;
    used for the domain of F in Federer 4.5.9(2), p. 487.  Supplied
    proof detail. *)
Lemma subgraph_current_infinite_loci :
  (forall b : R, borel_set [set x | b%:E < g x]) ->
  borel_set [set x | g x = +oo] /\ borel_set [set x | g x = -oo].
Proof.
move=> hsup; have hd := @extended_rationals_order_dense R.
have hsub := subgraph_current_sublevels hsup; split.
- have -> : [set x | g x = +oo] =
      \bigcap_(q in [set: rat]) [set x | d q < g x].
    apply/seteqP; split=> x /=; first by move=> hx q _; rewrite /= hx ltry.
    move=> h; apply: contrapT=> /eqP hx.
    have hlt : g x < +oo by rewrite lt_neqAle hx leey.
    have [q [hxq _]] := hd _ _ hlt.
    by have /= := h q I; rewrite ltNge (ltW hxq).
  apply: borel_set_countable_intersection; [exact: countableP|by exists 0%R|].
  by move=> q _; apply: hsup.
- have -> : [set x | g x = -oo] =
      \bigcap_(q in [set: rat]) [set x | g x < d q].
    apply/seteqP; split=> x /=; first by move=> hx q _; rewrite /= hx ltNyr.
    move=> h; apply: contrapT=> /eqP hx.
    have hlt : -oo < g x by rewrite lt_neqAle eq_sym hx leNye.
    have [q [_ hqx]] := hd _ _ hlt.
    by have /= := h q I; rewrite ltNge (ltW hqx).
  apply: borel_set_countable_intersection; [exact: countableP|by exists 0%R|].
  by move=> q _; apply: hsub.
Qed.

End SubgraphCurrentLevels.
