(** O'Neil (1963), Lemma 1.5, pp. 132--133. The weighted
    rearrangement integrals use the positive real axis. Extend
    their density by zero to use scalar Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import ExtendedRealOrderTopology MeasureUP LebesgueScalarMeasure MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral MeasureBoundGraphEquivalence PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedPositiveDensity.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation star := (@oneil_1_2_rearrangement R X mu f).
Local Notation total g := (partial_function_total (fun x : R => (g x : extended_real_line R))).

Definition oneil_1_5_positive_rearranged_density (t : R) : \bar R :=
  if 0 < t then star t else 0%E.

Lemma oneil_1_5_positive_rearranged_density_nonnegative :
  measure_almost_everywhere Leb (partial_extended_nonnegative_locus (total oneil_1_5_positive_rearranged_density)).
Proof.
have LM := lebesgue_scalar_is_measure R.
apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _.
exists (oneil_1_5_positive_rearranged_density x); split; first by [].
by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> _; [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
Qed.

Lemma oneil_1_5_positive_rearranged_density_subset (A : set R) :
  (forall x, A x -> 0 < x) ->
  measure_subset_upper_integral Leb A (total oneil_1_5_positive_rearranged_density) =
    measure_subset_upper_integral Leb A (total star).
Proof.
move=> positive; rewrite /measure_subset_upper_integral.
apply: measure_upper_integral_graph_equivalent=> x value.
case: (pselect (A x))=> Ax.
- by rewrite !(partial_function_zero_extension_on _ _ _ Ax) /partial_function_total /=
    /oneil_1_5_positive_rearranged_density (positive x Ax).
by rewrite !(partial_function_zero_extension_off _ _ _ Ax).
Qed.

End RearrangedPositiveDensity.
