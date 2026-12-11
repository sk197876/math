(** Federer (1969), 4.1.31, pp. 391–392:
    in ambient dimension one the original
    bounded-open connected-boundary hypotheses force the
    open set and its boundary to
    be empty. The metric here is
    the original Euclidean norm metric used
    for actual current spaces. No current,
    mass, normality or submanifold hypothesis is
    needed for this endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness NormMetric InnerOwnNormTopology
  InnerOwnNormBoundary InnerNormConnectedAdapter CoveringFamilyUP
  EuclideanNormBoundedClosureCompact EuclideanOneOpenBoundaryDisconnected.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GaussGreenDimensionOne.
Variable R:realType.
Local Notation X:=(R_n R 1).
Local Notation hB:=(@euclidean_inner_productP R 1).
Local Notation IT:=(inner_metric_space hB).
Local Notation XT:=(real_norm_metric_space (inner_norm_real_norm hB)).
Variable A:set X.

(** Source for [bounded_open_one_boundary_not_connected]:
    the one-dimensional topological endpoint of
    4.1.31, pp. 391–392, in the
    actual norm-metric interface. Equal distances,
    open sets and boundaries transfer the
    preceding original-inner-metric proof. No convexity
    or connectedness of A is imposed. *)
Theorem bounded_open_one_boundary_not_connected:
  @open XT A -> @metric_set_bounded R XT A -> A !=set0 ->
  ~@connected XT (@closure XT A `\` @interior XT A).
Proof.
move=>hOpen hBound hNonempty hConnected.
have hOpenInner:@open IT A:=(inner_own_norm_open_iff hB A).2 hOpen.
have hBoundInner := @euclidean_norm_metric_bounded_inner R 1 A hBound.
have hBoundary : @connected IT (@closure IT A `\` @interior IT A).
  rewrite (@inner_own_norm_boundary R X (@euclidean_inner_product R 1) hB A).
  exact: ((@inner_norm_connectedP R X (@euclidean_inner_product R 1) hB _).2 hConnected).
exact: (@euclidean_one_bounded_open_boundary_not_connected R A
  hOpenInner hBoundInner hNonempty hBoundary).
Qed.

(** Source for [bounded_open_one_connected_boundary_empty]:
    empty A is the only remaining
    one-dimensional case of the original bounded
    open set with connected boundary,
    supporting 4.1.31, pp. 391–392. *)
Theorem bounded_open_one_connected_boundary_empty:
  @open XT A -> @metric_set_bounded R XT A ->
  @connected XT (@closure XT A `\` @interior XT A) -> A=set0.
Proof.
move=>hOpen hBound hConnected;apply/seteqP;split.
- move=>x hx;exfalso.
  apply:(bounded_open_one_boundary_not_connected hOpen hBound _ hConnected).
  by exists x.
- by move=>x hx.
Qed.

(** Source for [gauss_green_dimension_one_empty]:
    the literal original boundary B also
    vanishes in ambient dimension one,
    4.1.31, pp. 391–392. Class-one boundary
    regularity and orientability are unnecessary
    for this supporting endpoint conclusion. *)
Theorem gauss_green_dimension_one_empty (B:set X):
  @open XT A -> @metric_set_bounded R XT A ->
  B=(@closure XT A `\` @interior XT A) ->
  @connected XT B -> A=set0 /\ B=set0.
Proof.
move=>hOpen hBound hBoundary hConnected.
have hEmpty:A=set0.
  have hBoundaryConnected:@connected XT (@closure XT A `\` @interior XT A).
    by rewrite -hBoundary.
  exact:bounded_open_one_connected_boundary_empty hOpen hBound hBoundaryConnected.
split;first exact:hEmpty.
rewrite hBoundary hEmpty closure0.
apply/seteqP;split;first by move=>x [hx _].
by move=>x hx.
Qed.
End GaussGreenDimensionOne.
