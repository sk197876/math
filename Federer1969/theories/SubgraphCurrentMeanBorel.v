(** Federer (1969), 4.5.9(2), p. 487: F = (lambda + mu)/2 is a Borel
    function.  F is the partial function of [subgraph_current_mean]
    (sum of 2.1.1, p. 51); it is shown that its domain is a Borel set
    and that F^(-1)(U) is a Borel set for every open subset U of the
    extended real line.  The superlevel sets of (lambda + mu)/2 are
    unions over rationals q of {lambda > q} cap {mu > 2b - q}.
    Supplied proof details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From mathcomp Require Import ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric PartialFunctionUP ExtendedRealPartial BorelFunctionUP
  TopologicalBorel ExtendedRealOrderTopology CountableOrderIntervals
  StructureBorelOrderCriterion SubgraphCurrentHead SubgraphCurrentLevels
  SubgraphCurrentBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SubgraphCurrentMeanBorel.
Variable R : realType.
Local Notation d q := ((ratr q : R)%:E).

(** Source for [subgraph_current_sum_superlevel]: c < u + v if and only
    if q < u and c - q < v for some rational q, for extended reals u, v
    (mathcomp sum); used for F in the proof of Federer 4.5.9(2),
    p. 487.  Supplied proof detail. *)
Lemma subgraph_current_sum_superlevel (c : R) (u v : \bar R) :
  c%:E < u + v <-> exists q : rat, d q < u /\ (c - ratr q)%:E < v.
Proof.
have hd := @extended_rationals_order_dense R.
split; last first.
  move=> [q [hq hv]]; have := lteD hq hv.
  by rewrite -EFinD addrC subrK.
case: u=> [u||]; case: v=> [v||] //=; rewrite ?addeNy ?addNye //=.
- rewrite -EFinD lte_fin=> h.
  have [q [h1 h2]] : exists q : rat, (c - v)%:E < d q /\ d q < u%:E.
    by apply: hd; rewrite lte_fin; lra.
  by exists q; split=> //; move: h1; rewrite !lte_fin; lra.
- move=> _; have [q [_ hq]] := hd -oo u%:E (ltNyr u).
  by exists q; split=> //; exact: ltry.
- move=> _; have [q [h1 _]] := hd (c - v)%:E +oo (ltry _).
  by exists q; split; [exact: ltry|move: h1; rewrite !lte_fin; lra].
- move=> _; have [q _] := hd c%:E +oo (ltry _).
  by exists q; split; exact: ltry.
Qed.

(** Source for [subgraph_current_half_superlevel]: b < s/2 if and only
    if 2b < s, for s in the extended real line; F = (lambda + mu)/2 in
    Federer 4.5.9, p. 482.  Supplied proof detail. *)
Lemma subgraph_current_half_superlevel (b : R) (s : \bar R) :
  b%:E < s * (2%:R^-1)%:E <-> (2 * b)%:E < s.
Proof.
have h2 : 0 < (2%:R^-1 : R)%:E by rewrite lte_fin invr_gt0 ltr0n.
case: s=> [s||].
- by rewrite -EFinM !lte_fin; split=> h; lra.
- by rewrite gt0_mulye //; split=> _; exact: ltry.
- by rewrite gt0_mulNye //; split=> h; exfalso; move: h;
    rewrite ltNge leNye.
Qed.

(** Source for [subgraph_current_borel_intersection]: the intersection
    of two Borel sets is Borel (2.2.1, p. 60); supporting lemma for
    Federer 4.5.9(2), p. 487. *)
Lemma subgraph_current_borel_intersection (T : topologicalType)
    (A B : set T) : borel_set A -> borel_set B -> borel_set (A `&` B).
Proof.
move=> hA hB; rewrite -[B]setCK -setDE.
by apply: borel_set_difference=> //; apply: borel_set_complement.
Qed.

(** Source for [subgraph_current_borel_union]: the union of two Borel
    sets is Borel (2.2.1, p. 60); supporting lemma for Federer
    4.5.9(2), p. 487. *)
Lemma subgraph_current_borel_union (T : topologicalType) (A B : set T) :
  borel_set A -> borel_set B -> borel_set (A `|` B).
Proof.
move=> hA hB; rewrite -[A `|` B]setCK setCU; apply: borel_set_complement.
by apply: subgraph_current_borel_intersection; apply: borel_set_complement.
Qed.

Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Variable f : R_n R n -> R.
Local Notation lam := (subgraph_current_lower f).
Local Notation mu := (subgraph_current_upper f).
Local Notation F := (subgraph_current_mean f).

(** Source for [subgraph_current_mean_value]: the value [lambda(x) +
    mu(x)]/2 of F, Federer 4.5.9, p. 482, extended to all x by the
    mathcomp sum.  Supporting definition. *)
Definition subgraph_current_mean_value (x : Z) : \bar R :=
  (lam x + mu x) * (2%:R^-1)%:E.

(** Source for [subgraph_current_mean_preimage]: F^(-1)(U) = dom F cap
    {x : [lambda(x) + mu(x)]/2 in U}, with dom F the set where the sum
    is defined (2.1.1, p. 51); Federer 4.5.9, p. 482.  Supporting
    lemma. *)
Lemma subgraph_current_mean_preimage (U : set (\bar R)) :
  partial_function_preimage F U =
  [set x | adde_def (lam x) (mu x)] `&`
    (subgraph_current_mean_value @^-1` U).
Proof.
apply/seteqP; split=> x /=.
- move=> [y [[s [hs ->]] hU]]; move: hs hU; rewrite /extended_add.
  by case: ifP=> // hdef [<-] hU.
- move=> [hdef hU]; exists (subgraph_current_mean_value x); split=> //.
  by exists (lam x + mu x); rewrite /extended_add hdef.
Qed.

(** Source for [subgraph_current_mean_domain_borel]: the domain of F
    is a Borel set, Federer 4.5.9(2), p. 487: its complement is
    {lambda = oo, mu = -oo} cup {lambda = -oo, mu = oo}.  Supplied
    proof detail. *)
Lemma subgraph_current_mean_domain_borel :
  borel_set [set x : Z | adde_def (lam x) (mu x)].
Proof.
have [hl1 hl2] := subgraph_current_infinite_loci
  (@subgraph_current_lower_superlevel_borel R n f).
have [hm1 hm2] := subgraph_current_infinite_loci
  (subgraph_current_superlevels
    (@subgraph_current_upper_sublevel_borel R n f)).
have -> : [set x : Z | adde_def (lam x) (mu x)] =
    ~` (([set x | lam x = +oo] `&` [set x | mu x = -oo]) `|`
      ([set x | lam x = -oo] `&` [set x | mu x = +oo])).
  apply/seteqP; split=> x /=; rewrite /adde_def.
  - move=> /andP [h1 h2] [] [/eqP e1 /eqP e2].
      by move: h1; rewrite e1 e2.
    by move: h2; rewrite e1 e2.
  - move=> h; apply/andP; split; apply/negP=> /andP [/eqP e1 /eqP e2];
      apply: h; [left|right]; by split.
apply: borel_set_complement; apply: subgraph_current_borel_union;
  exact: subgraph_current_borel_intersection.
Qed.

(** Source for [subgraph_current_mean_value_borel]: x -> [lambda(x) +
    mu(x)]/2 is a Borel function, Federer 4.5.9(2), p. 487.  Supplied
    proof detail. *)
Lemma subgraph_current_mean_value_borel :
  is_borel_function (subgraph_current_mean_value : Z -> extended_real_line R).
Proof.
apply: structure_borel_from_strict_superlevels=> b.
have -> : [set x | b%:E < subgraph_current_mean_value x] =
    \bigcup_(q in [set: rat])
      ([set x | d q < lam x] `&` [set x | (2 * b - ratr q)%:E < mu x]).
  apply/seteqP; split=> x /=.
  - move/subgraph_current_half_superlevel/subgraph_current_sum_superlevel.
    by move=> [q hq]; exists q.
  - move=> [q _ hq]; apply/subgraph_current_half_superlevel.
    by apply/subgraph_current_sum_superlevel; exists q.
apply: borel_set_countable_union; first exact: countableP.
move=> q _; apply: subgraph_current_borel_intersection.
  exact: subgraph_current_lower_superlevel_borel.
apply: subgraph_current_superlevels.
exact: subgraph_current_upper_sublevel_borel.
Qed.

(** Source for [subgraph_current_mean_borel]: "F [is a] Borel
    function", Federer 4.5.9(2), p. 487: the domain of F is Borel and
    F^(-1)(U) is Borel for every open U (2.2.14, p. 70).  Formalisation
    for every real f. *)
Theorem subgraph_current_mean_borel :
  borel_set (partial_function_domain F) /\
  forall U : set (extended_real_line R), open U ->
    borel_set (partial_function_preimage F U).
Proof.
have hdom : partial_function_domain F = partial_function_preimage F setT.
  by apply/seteqP; split=> x [y hy]; exists y=> //; case: hy.
split; first by rewrite hdom subgraph_current_mean_preimage setIT;
  exact: subgraph_current_mean_domain_borel.
move=> U hU; rewrite subgraph_current_mean_preimage.
apply: subgraph_current_borel_intersection.
  exact: subgraph_current_mean_domain_borel.
exact: subgraph_current_mean_value_borel.
Qed.

End SubgraphCurrentMeanBorel.
