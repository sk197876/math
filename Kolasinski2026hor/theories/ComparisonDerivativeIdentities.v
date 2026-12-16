(** Kolasiński, Corollary 9.4. Re-express the two functions of
    the sheet values through the translated multiple point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import ComparisonMultiplePointTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDerivativeIdentities.
Variables (R : realType) (l Q : nat).
Local Notation E := (R_n R l).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R l)).
Local Notation MP := (menne_multiple_point_space X Q).
Local Notation G := (@menne_matching_distance R X Q).
Local Notation translate := (@mk2_9_3_translate_multiple_point R l Q).
Local Notation average := (@menne_multiple_point_average R l Q).

Lemma mk2_9_4_average_of_translated_multiple_point (u : E) (P : MP) :
  (0 < Q)%N -> average (translate u P) = average P+u.
Proof.
move=> Q0.
have [a <-] := menne_qpoint_tuple_exists P.
rewrite mk2_9_3_translate_multiple_point_tuple !menne_multiple_point_averageE.
under eq_bigr do rewrite tnth_mktuple.
have Q_nonzero : (Q%:R : R) != 0 by rewrite pnatr_eq0 -lt0n.
have scaled : (Q%:R)^-1 *: (u*+Q) = u.
  by rewrite -scaler_nat scalerA (mulVf Q_nonzero) scale1r.
by rewrite big_split sumr_const card_ord scalerDr scaled.
Qed.

Lemma mk2_9_4_distance_to_comparison_height (u : E) (P : MP) :
  G P (menne_repeated_point Q (u:X)) = G (translate (-u) P) (menne_repeated_point Q (0:X)).
Proof.
have repeated : translate (-u) (menne_repeated_point Q (u:X)) = menne_repeated_point Q (0:X).
  rewrite /menne_repeated_point mk2_9_3_translate_multiple_point_tuple.
  congr (menne_qpoint_of_tuple _); apply: eq_from_tnth=> j.
  by rewrite !tnth_mktuple subrr.
by rewrite -repeated mk2_9_3_translate_multiple_point_isometry.
Qed.

End ComparisonDerivativeIdentities.
