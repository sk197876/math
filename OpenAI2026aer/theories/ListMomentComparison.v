(** OpenAI (2026), Corollary 2.8. The moment of the distance
    to a matched list. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom GeometricPowerBounds.
From OpenAI2026aer Require Import NormalList ListMatching.

From Federer Require Import RealPower RealPowerSumBound MeasureUP MeasureBasic
  MeasureIntegralUP SummableRealFunctionUP FiniteSignedRealIntegral SummableRealArithmetic
  StieltjesDistributionFunction CharacteristicFunctionUP CharacteristicFunctionSealed.
From CalderonZygmund1952 Require Import CellIntegrals.

From Federer Require Import MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ListMomentComparison.
Variables (R : realType) (j q : nat) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variable qp : (0 < q)%N.
Variables (u v : 'I_q -> R_n R j) (g : X -> R_n R j).
Local Notation dist l x := (aer_list_distance qp l (g x)).
Local Notation pow := (@real_power R).
Variables (p e a b M : R).
Local Notation int l z := (is_measure_integral mu
  (real_total_integrand (fun x => pow (dist l x) p)) z%:E).

(** Source for [aer_list_moment_comparison]: blueprint
    eq:lt:polynomial-dilation. The displacement of the two lists
    contributes its pth power times the mass of the patch. *)
Theorem aer_list_moment_comparison :
  0 < p -> 0 <= e -> aer_matches u v e ->
  (mu setT <= M%:E)%E -> int u a -> int v b ->
  a <= pow 2 p * (b + pow e p*M).
Proof.
move=> pp en near mass ia ib.
have fin : mu setT \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mm _)).
  exact (le_lt_trans mass (ltry _)).
have le : fine (mu setT) <= M by rewrite -lee_fin (fineK fin).
have ci := cz_constant_integral mm (pow e p) (measure_measurable_whole mm) (esym (fineK fin)).
have hi := real_total_integral_scale mm (pow 2 p) (real_total_integral_add mm ib ci).
apply: (le_trans _ (ler_wpM2l (real_power_nonnegative 2 p)
  (lerD (lexx b) (ler_wpM2l (real_power_nonnegative e p) le)))).
apply: (real_total_integral_le mm ia hi)=> x.
rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) I) mulr1.
have nn (l : 'I_q -> R_n R j) : 0 <= dist l x by rewrite /aer_list_distance inner_norm_nonnegative.
have hit := aer_list_distance_match qp (g x) (aer_matches_sym near).
exact (le_trans (real_power_monotone (nn u) hit pp) (real_power_sum_bound pp (nn v) en)).
Qed.
End ListMomentComparison.
