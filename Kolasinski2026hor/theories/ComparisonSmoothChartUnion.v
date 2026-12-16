(** Kolasiński, Lemma 10.13(2). Unite the countable smooth
    coverings obtained on the individual graph charts. The same
    submanifolds carry the absolutely continuous measure. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureAbsoluteContinuity FiniteInnerSmoothSubmanifoldUP.
From MK2 Require Import SupportRectifiability ComparisonHolderChartUnion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

Section ComparisonSmoothChartUnion.
Variables (R : realType) (n k : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R X k).
Local Notation smooth := (@is_euclidean_smooth_submanifold R n k).
Variables (A : set X) (F : J -> set X).

Theorem mk2_10_13_join_smooth_chart_covers :
  measure_almost_included H A (\bigcup_a F a) ->
  (forall a, @mk2_has_countable_manifold_cover R n k smooth (F a)) ->
  @mk2_has_countable_manifold_cover R n k smooth A.
Proof.
exact: (@mk2_10_8_join_chart_covers R n k J smooth A F).
Qed.

Theorem mk2_10_13_smooth_cover_carries_measure (mu : set X -> \bar R) (S : set X) :
  @mk2_has_countable_manifold_cover R n k smooth A ->
  is_absolutely_continuous_measure mu (measure_restrict H A) -> H (S `\` A) = 0%E ->
  exists C : set (set X), countable C /\ (forall B, C B -> smooth B) /\
    measure_almost_included H A (\bigcup_(B in C) B) /\
    measure_almost_included H S (\bigcup_(B in C) B) /\
    measure_almost_everywhere mu (\bigcup_(B in C) B).
Proof.
exact: (@mk2_10_8_chart_cover_carries_measure R n k smooth A mu S).
Qed.

End ComparisonSmoothChartUnion.
