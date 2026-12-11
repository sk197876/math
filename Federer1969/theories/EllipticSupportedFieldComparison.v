(** Federer (1969), 5.2.3, p. 536: a field supported on
    the cutoff ball is bounded in L² by the restriction of
    its pointwise majorant to the same ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import InnerProductUP InnerMetric InnerNorm
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionUP PartialZeroExtension MeasurableZeroExtension
  EllipticL2 EllipticRestrictedL2 EllipticL2Domination.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_supported_field_comparison]: the
    norm of the differentiated cutoff and that of phi f in
    the energy estimate, Federer 5.2.3, p. 536. *)
Theorem elliptic_supported_field_comparison (R : realType) (X : choiceType)
    (V W : lmodType R) (B : V -> V -> R) (C : W -> W -> R)
    (hB : is_inner_product B) (hC : is_inner_product C)
    (mu : set X -> \bar R) (hm : is_measure mu) (S : set X)
    (f : partial_function X (inner_metric_space hB))
    (g : partial_function X (inner_metric_space hC)) (L a : R) :
  0<L -> measure_measurable mu S ->
  is_measure_measurable_function mu f -> is_measure_measurable_function mu g ->
  elliptic_l2_norm (measure_restrict mu S) g=a%:E ->
  measure_almost_everywhere mu [set x | exists u v,
    partial_function_graph f x u /\ partial_function_graph g x v /\
    ((S x -> inner_norm hB u<=L*inner_norm hC v) /\ (~S x -> u=0))] ->
  exists b : R, elliptic_l2_norm mu f=b%:E /\ 0<=b /\ b<=L*a.
Proof.
move=> hL hS hf hg ha hDom.
pose G := @partial_function_zero_extension X (inner_metric_space hC) 0 S g.
have hMG := @measurable_zero_extension R X (inner_metric_space hC) mu hm 0 S g hS hg.
have hSNorm := @elliptic_l2_norm_zero_extension R X W C hC mu hm S g hS hg.
rewrite ha in hSNorm.
apply: (@elliptic_l2_domination_finite R X V W B C hB hC mu hm f G L a
  hL hf hMG hSNorm).
apply: (measure_almost_everywhere_mono hm _ hDom)=> x [u [v [hu [hv [hOn hOff]]]]].
case: (pselect (S x))=> hx.
- exists u,v; split=> //; split; last exact: hOn.
  by apply/partial_function_zero_extension_graph; left.
exists u,(0 : W); split=> //; split.
- by apply/partial_function_zero_extension_graph; right.
by rewrite (hOff hx) !inner_norm0 mulr0.
Qed.
