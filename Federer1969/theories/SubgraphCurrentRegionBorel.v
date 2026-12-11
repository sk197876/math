(** Federer (1969), 4.5.9, p. 482: the sets
      G = R^(n+1) cap {y : mu(y_1, ..., y_n) >= y_(n+1)},
      C = R^(n+1) cap {y : lambda(y_1, ..., y_n) <= y_(n+1)
        <= mu(y_1, ..., y_n)}
    are Borel subsets of R^(n+1), hence L^(n+1) measurable, so that
    E^(n+1) restricted G is defined (4.1.7, p. 358).  Federer uses this
    tacitly in the definition of S.  Supplied proof details: the
    complement of G is the countable union over rationals q of
    {y : mu(p y) < q} cap {y : q < Y_(n+1)(y)}, and similarly for the
    complement of C, by 4.5.9(2) (proved on p. 487) and the continuity
    of p and Y_(n+1).  These results hold for every real function f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology normedtype.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions MeasureUP BorelFunctionUP
  BorelFunctionBasic TopologicalBorel ExtendedRealOrderTopology
  CountableOrderIntervals EuclideanCoordinateTopology EuclideanLebesgueBoxes
  EuclideanBlockLinearMaps NormalTopSlab SubgraphCurrentHead
  SubgraphCurrentLevels SubgraphCurrentBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SubgraphCurrentRegionBorel.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation W := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation d q := ((ratr q : R)%:E).
Variable f : R_n R n -> R.
Local Notation lam := (subgraph_current_lower f).
Local Notation mu := (subgraph_current_upper f).

(** Source for [subgraph_current_projection_continuous]: the projection
    p : R^(n+1) -> R^n, p(y) = (y_1, ..., y_n) of Federer 4.5.8, p. 481,
    is continuous; used for the measurability of G and C in 4.5.9,
    p. 482.  Supplied proof detail. *)
Lemma subgraph_current_projection_continuous :
  continuous (fun y : W => (p y : Z)).
Proof.
apply: euclidean_map_continuous => i.
have -> : (fun y : W => (p y i : R^o)) = (fun y : W => (y (lshift 1 i) : R^o)).
  by apply: funext => y; rewrite /= ffunE.
exact: euclidean_coordinate_continuous.
Qed.

(** Source for [subgraph_current_height_open]: {y : q < y_(n+1)} and
    {y : y_(n+1) < q} are open subsets of R^(n+1), Federer 4.5.8,
    p. 481 (Y_(n+1) is a coordinate function, 4.1.6); used for G and C
    in 4.5.9, p. 482.  Supplied proof detail. *)
Lemma subgraph_current_height_open (b : R) :
  open [set y : W | b%:E < (Y y)%:E] /\ open [set y : W | (Y y)%:E < b%:E].
Proof.
have hc := @euclidean_coordinate_continuous R (n + 1) (rshift n ord0).
have hY : (fun y : W => (Y y : R^o)) = (fun y : W => (y (rshift n ord0) : R^o)).
  by apply: funext => y; rewrite normal_top_height_value.
split.
- have -> : [set y : W | b%:E < (Y y)%:E] =
      (fun y : W => (Y y : R^o)) @^-1` [set t : R^o | (b < t)%R].
    by apply: funext => y; rewrite /= lte_fin.
  rewrite hY; apply: open_comp; [by move=> y _; exact: hc|exact: open_gt].
- have -> : [set y : W | (Y y)%:E < b%:E] =
      (fun y : W => (Y y : R^o)) @^-1` [set t : R^o | (t < b)%R].
    by apply: funext => y; rewrite /= lte_fin.
  rewrite hY; apply: open_comp; [by move=> y _; exact: hc|exact: open_lt].
Qed.

(** Source for [subgraph_current_region_borel]: G is a Borel subset of
    R^(n+1), Federer 4.5.9, p. 482: its complement is the union over
    rational q of {y : mu(p y) < q} cap {y : q < y_(n+1)}, with mu Borel
    by 4.5.9(2), p. 487.  Supplied proof detail. *)
Lemma subgraph_current_region_borel :
  borel_set (subgraph_current_region f : set W).
Proof.
have hd := @extended_rationals_order_dense R.
have hC : ~` (subgraph_current_region f : set W) =
    \bigcup_(q in [set: rat])
      ([set y : W | mu (p y) < d q] `&` [set y : W | d q < (Y y)%:E]).
  apply/seteqP; split => y /=.
    move/negP; rewrite -ltNge => /hd [q [h1 h2]].
    by exists q => //; split.
  by case=> q _ [h1 h2]; apply/negP; rewrite -ltNge; exact: lt_trans h2.
rewrite -[subgraph_current_region f]setCK; apply: borel_set_complement.
rewrite hC; apply: borel_set_countable_union; first exact: countableP.
move=> q _; rewrite -[X in _ `&` X]setCK -setDE.
apply: borel_set_difference; last first.
  by apply: borel_set_complement; exact: open_borel_set
    (subgraph_current_height_open _).1.
exact: (borel_function_preimage (continuous_borel_function
  subgraph_current_projection_continuous)
  (subgraph_current_upper_sublevel_borel f (ratr q))).
Qed.

(** Source for [subgraph_current_core_borel]: C is a Borel subset of
    R^(n+1), Federer 4.5.9, p. 482: C is the intersection of G with
    the complement of the union over rational q of
    {y : y_(n+1) < q} cap {y : q < lambda(p y)}, with lambda Borel by
    4.5.9(2), p. 487.  Supplied proof detail. *)
Lemma subgraph_current_core_borel :
  borel_set (subgraph_current_core f : set W).
Proof.
have hd := @extended_rationals_order_dense R.
have hL : ~` [set y : W | lam (p y) <= (Y y)%:E] =
    \bigcup_(q in [set: rat])
      ([set y : W | d q < lam (p y)] `&` [set y : W | (Y y)%:E < d q]).
  apply/seteqP; split => y /=.
    move/negP; rewrite -ltNge => /hd [q [h1 h2]].
    by exists q => //; split.
  by case=> q _ [h1 h2]; apply/negP; rewrite -ltNge; exact: lt_trans h1.
have -> : (subgraph_current_core f : set W) =
    subgraph_current_region f `&` [set y : W | lam (p y) <= (Y y)%:E].
  by apply/seteqP; split => y /= [h1 h2].
rewrite -[X in _ `&` X]setCK -setDE.
apply: borel_set_difference; first exact: subgraph_current_region_borel.
rewrite hL; apply: borel_set_countable_union; first exact: countableP.
move=> q _; rewrite -[X in _ `&` X]setCK -setDE.
apply: borel_set_difference; last first.
  by apply: borel_set_complement; exact: open_borel_set
    (subgraph_current_height_open _).2.
exact: (borel_function_preimage (continuous_borel_function
  subgraph_current_projection_continuous)
  (subgraph_current_lower_superlevel_borel f (ratr q))).
Qed.

(** Source for [subgraph_current_region_measurable]: G and C are
    L^(n+1) measurable, so that E^(n+1) restricted G is defined in
    Federer 4.5.9, p. 482 (4.1.7, p. 358; Borel sets are L^(n+1)
    measurable, 2.2.3).  Supplied proof detail. *)
Lemma subgraph_current_region_measurable :
  measure_measurable (@euclidean_lebesgue_measure R (n + 1)%N)
    (subgraph_current_region f : set W) /\
  measure_measurable (@euclidean_lebesgue_measure R (n + 1)%N)
    (subgraph_current_core f : set W).
Proof.
split; apply: euclidean_borel_measurable.
  exact: subgraph_current_region_borel.
exact: subgraph_current_core_borel.
Qed.

End SubgraphCurrentRegionBorel.
