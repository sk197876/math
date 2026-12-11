(** Federer (1969), 5.2.1, p. 532. The diagonal pairing gives
    the squared norm. Use the inner-product norm of 1.7.1
    and the original integrand of 2.4.12. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal.
From Federer Require Import InnerProductUP InnerNorm InnerMetric
  PartialFunctionUP PartialFunctionPair PartialFunctionPostcomposition
  PartialFunctionBinaryOperation PartialFunctionExtensionality PartialNormPower
  MeasureIntegralUP MeasureUP MeasurableFunctionUP EllipticL2
  ExtendedPositivePower RealPower RealPowerNaturalHausdorff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_inner_product_diagonal]: Federer 5.2.1,
    p. 532, first display. The integrand in the diagonal pairing is
    the square of the norm on the original domain. *)
Lemma elliptic_inner_product_diagonal (R : realType) (X : Type)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function X (inner_metric_space hB)) :
  elliptic_inner_product_field B f f = partial_norm_power (inner_norm hB) 2%R f.
Proof.
apply: partial_function_graph_extensionality=> x a.
split.
- move=> [[u v] [[hu hv] [_ ha]]].
  have eq_uv := partial_function_single_valued hu hv.
  exists u; split=> //.
  have hu_pow : real_power (inner_norm hB u) 2 = B u u.
    by rewrite (real_power_natural_exponent 2%N (inner_norm_nonnegative hB u)) inner_norm_sqr.
  change ((real_power (inner_norm hB u) 2)%:E = a).
  rewrite hu_pow.
  by rewrite -eq_uv in ha.
- move=> [u [hu ha]].
  exists (u,u); split; first by split.
  split=> //.
  change ((real_power (inner_norm hB u) 2)%:E = a) in ha.
  by move: ha; rewrite (real_power_natural_exponent 2%N (inner_norm_nonnegative hB u)) inner_norm_sqr.
Qed.

(** Source for [elliptic_l2_norm_diagonal]: Federer 5.2.1,
    p. 532, first display. The norm is the nonnegative root
    of the diagonal pairing, including an infinite value. *)
Theorem elliptic_l2_norm_diagonal (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function X (inner_metric_space hB)) a :
  is_measure mu -> is_measure_measurable_function mu f ->
  elliptic_l2_pairing mu B f f a ->
  elliptic_l2_norm mu f = extended_positive_power a (2%R^-1).
Proof.
move=> hmu hf.
rewrite /elliptic_l2_pairing (@elliptic_inner_product_diagonal R X V B hB f).
exact: elliptic_l2_norm_of_integral.
Qed.
