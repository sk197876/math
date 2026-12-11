(** Federer (1969), 4.5.9(5), pp. 482 and following. A strict
    inequality with one of the approximate limits gives a
    zero-density exceptional subset of the base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions PartialFunctionUP PartialFunctionBasic
  MeasureSetDensity
  MeasureApproximateOrderLimits CenteredBallRelations SubgraphCurrentHead
  SubgraphCurrentBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section SubgraphCoreDensityThreshold.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation negligible A x :=
  (partial_function_graph (measure_set_density Leb V A) x 0).
Variable f : R_n R n -> R.
Local Notation lower := (subgraph_current_lower f).
Local Notation upper := (subgraph_current_upper f).
Local Notation fE := (subgraph_current_function f).

(** Source for [subgraph_core_upper_threshold_density]: the strict
    upper inequality outside C in Federer 4.5.9(5), using the
    approximate upper limit characterization of 2.9.12. *)
Lemma subgraph_core_upper_threshold_density (x : Z) (a : R) :
  upper x < a%:E -> negligible [set z : Z | (a < f z)%R] x.
Proof.
move=> h.
have hBelow : [set y : Z | upper y < a%:E] x := h.
rewrite (@subgraph_current_upper_sublevel R n f a) in hBelow.
have [q hqa hq] := hBelow.
pose c := (ratr q : R)%:E.
apply: (@subgraph_current_zero_density_mono R n _
  (~` partial_function_preimage fE [set v | v <= c]) x) _ hq.
move=> y hy [v [hv hvle]].
have ev : (f y)%:E = v := hv.
have hc : c < a%:E := hqa.
have hAY : a%:E < (f y)%:E by rewrite lte_fin.
rewrite -ev in hvle.
by have := lt_le_trans (lt_trans hc hAY) hvle; rewrite ltxx.
Qed.

(** Source for [subgraph_core_lower_threshold_density]: the strict
    lower inequality outside C in Federer 4.5.9(5), using the
    order-dual approximate limit characterization. *)
Lemma subgraph_core_lower_threshold_density (x : Z) (a : R) :
  a%:E < lower x -> negligible [set z : Z | (f z < a)%R] x.
Proof.
move=> h.
have hAbove : [set y : Z | a%:E < lower y] x := h.
rewrite (@subgraph_current_lower_superlevel R n f a) in hAbove.
have [q haq hq] := hAbove.
pose c := (ratr q : R)%:E.
apply: (@subgraph_current_zero_density_mono R n _
  (~` partial_function_preimage fE [set v | c <= v]) x) _ hq.
move=> y hy [v [hv hvle]].
have ev : (f y)%:E = v := hv.
have hc : a%:E < c := haq.
have hYA : (f y)%:E < a%:E by rewrite lte_fin.
rewrite -ev in hvle.
by have := lt_le_trans (lt_trans hYA hc) hvle; rewrite ltxx.
Qed.
End SubgraphCoreDensityThreshold.
