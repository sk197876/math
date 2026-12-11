(** Federer (1969), 5.2.1, p. 532, and 5.2.3, pp. 536–537:
    exact graph forms of the pairing when a test is a total
    representative of a function on the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP PartialFunctionBasic PartialFunctionPair
  PartialFunctionBinaryOperation MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP EllipticL2.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_right_total_pairing_graph]: the
    partial-field pairing in Federer 5.2.1, p. 532, when
    the second factor is the total test of 5.2.3, p. 536. *)
Lemma elliptic_right_total_pairing_graph (R : realType) (X : Type)
    (V : lmodType R) (B : V -> V -> R) (Omega : partial_function X V)
    (f : X -> V) x z :
  partial_function_graph (elliptic_inner_product_field B Omega (partial_function_total f)) x z <->
  exists w, partial_function_graph Omega x w /\ (B w (f x))%:E = z.
Proof.
split.
- move=> [[w y] [[hw <-] [_ hz]]]; by exists w.
- move=> [w [hw hz]]; exists (w,f x); by repeat split.
Qed.

(** Source for [elliptic_total_pairing_integral_iff]: the
    total-field form of the pairing definition, Federer 5.2.1,
    p. 532, used in the zeroth-order cancellation on p. 536. *)
Lemma elliptic_total_pairing_integral_iff (R : realType)
    (X : choiceType) (V : lmodType R) (B : V -> V -> R)
    (mu : set X -> \bar R) (f g : X -> V) (v : \bar R) :
  elliptic_l2_pairing mu B (partial_function_total f) (partial_function_total g) v
  <-> is_measure_integral mu (real_total_integrand (fun x => B (f x) (g x))) v.
Proof.
have he x z :
    partial_function_graph (elliptic_inner_product_field B
      (partial_function_total f) (partial_function_total g)) x z <->
    partial_function_graph (real_total_integrand (fun y => B (f y) (g y))) x z.
  rewrite real_total_integrand_graph; split.
  - by move=> [[a b] [[<- <-] [_ ->]]].
  - move=> <-; exists (f x,g x); by repeat split.
split=> h.
- exact: measure_integral_graph_equivalent he h.
- exact: measure_integral_graph_equivalent (fun x z => iff_sym (he x z)) h.
Qed.

