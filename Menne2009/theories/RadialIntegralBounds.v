(** Menne (2009), proof of 2.5 by the variant of Allard 8.3, p. 256.
    The variation integral on the superlevel and the signed
    boundary integral on its shell are bounded by the mass of
    their respective integration sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  SubsetAbsoluteIntegral SubsetIntegralUpperConstant PartialZeroExtension PartialFunctionUP
  PartialAbsolutePartsGraph ExtendedRealOrderTopology SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialIntegralBounds.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis measure_mu : is_measure mu.
Variables (S : set X) (F : X -> R).

Lemma menne2009_2_5_radial_subset_upper a :
  measure_measurable mu S ->
  (forall x, S x -> F x <= 1) ->
  is_measure_subset_integral mu S (real_total_integrand F) a%:E ->
  (a%:E <= mu S)%E.
Proof.
move=> meas_S bound integral.
have compare := @subset_integral_positive_constant_upper_bound R X mu measure_mu S
  (real_total_integrand F) a%:E 1 meas_S ltr01 _ integral.
rewrite mul1e in compare.
apply: compare=> x z Sx /real_total_integrand_graph <-.
by rewrite lee_fin; exact: bound x Sx.
Qed.

Lemma menne2009_2_5_radial_subset_absolute a :
  measure_measurable mu S ->
  (forall x, S x -> `|F x| <= 1) ->
  is_measure_subset_integral mu S (real_total_integrand F) a%:E ->
  ((`|a|)%:E <= mu S)%E.
Proof.
move=> meas_S bound integral.
have [b [absolute le_ab]] := subset_integral_absolute_bound measure_mu integral.
apply: le_trans le_ab _.
have compare := @subset_integral_positive_constant_upper_bound R X mu measure_mu S
  (partial_extended_function_absolute_value (real_total_integrand F)) b 1 meas_S ltr01 _ absolute.
rewrite mul1e in compare.
apply: compare=> x z Sx [w [/real_total_integrand_graph <- <-]].
by rewrite abse_EFin lee_fin; exact: bound x Sx.
Qed.

End RadialIntegralBounds.
