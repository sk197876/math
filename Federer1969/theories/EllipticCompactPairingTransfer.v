(** Federer (1969), 5.2.3, p. 536: in a pairing with a
    compactly supported test, the first factor can be
    restricted to the common compact support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import TensorUP Bilinear InnerProductUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralAlmostEquality PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension EllipticL2 EllipticPairingGraphs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_pairing_with_compact_test]: the
    local first-factor restriction used in the variational
    weak identity of Federer 5.2.3, p. 536. *)
Lemma elliptic_pairing_with_compact_test (R : realType) (X : choiceType)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (mu : set X -> \bar R) (hm : is_measure mu) (K : set X)
    (f g : X -> V) (a : R) :
  measure_almost_everywhere mu [set x | K x \/ g x=0] ->
  let F := partial_function_total f in
  let F0 := @partial_function_zero_extension X V 0 K F in
  (elliptic_l2_pairing mu B F (partial_function_total g) a%:E <->
   elliptic_l2_pairing mu B F0 (partial_function_total g) a%:E).
Proof.
move=> hSupp F F0.
have hSame : measure_almost_equal mu
    (elliptic_inner_product_field B F (partial_function_total g))
    (elliptic_inner_product_field B F0 (partial_function_total g)).
  apply: (measure_almost_everywhere_mono hm _ hSupp)=> x hx.
  exists (B (f x) (g x))%:E; split.
  - apply/elliptic_right_total_pairing_graph; by exists (f x).
  apply/elliptic_right_total_pairing_graph.
  case: (pselect (K x))=> hy.
  - exists (f x); split=> //.
    by apply/partial_function_zero_extension_graph; left.
  exists (0:V); split.
  - by apply/partial_function_zero_extension_graph; right.
  have hg : g x=0 by case: hx=> // hK; exfalso; exact: hy hK.
  by rewrite hg !(bil0r (inner_bilinear hB)).
split=> h.
- exact: (@measure_integral_almost_equal R X mu hm _ _ a%:E h hSame).
apply: (@measure_integral_almost_equal R X mu hm _ _ a%:E h).
apply: (measure_almost_everywhere_mono hm _ hSame)=> x [z [hz hw]].
by exists z.
Qed.
