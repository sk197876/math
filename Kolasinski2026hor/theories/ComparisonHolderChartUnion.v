(** Kolasiński, Theorem 10.8. The countable union and
    null-remainder arguments apply to any fixed chart class. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureAbsoluteContinuity FiniteInnerSmoothSubmanifoldUP.
From MK2 Require Import SupportRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

Section ComparisonHolderChartUnion.
Variables (R : realType) (n k : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R X k).
Variable chart_class : set X -> Prop.
Variables (A : set X) (F : J -> set X).

Theorem mk2_10_8_join_chart_covers :
  measure_almost_included H A (\bigcup_a F a) ->
  (forall a, @mk2_has_countable_manifold_cover R n k chart_class (F a)) ->
  @mk2_has_countable_manifold_cover R n k chart_class A.
Proof.
move=> covered covers_chart.
have measure_H := @hausdorff_measure_is_measure R X k.
have [C each] := choice covers_chart.
pose pieces := \bigcup_a C a.
exists pieces; split.
- apply: (bigcup_countable (countableP _))=> a _; exact: (each a).1.
split.
- by move=> B [a _ chart_B]; exact: (each a).2.1 B chart_B.
pose failure a := F a `\` (\bigcup_(B in C a) B).
have zero := @measure_null_countable_union R X J H measure_H setT failure
  (countableP _) (fun a _ => (each a).2.2).
have both := measure_null_union measure_H covered zero.
apply: (measure_null_subset measure_H _ both)=> x [Ax no_cover].
case: (pselect ((\bigcup_a F a) x))=> [[a _ Fx]|no_chart]; last by left; split.
right; exists a=> //; split; first exact Fx.
by move=> [B CB Bx]; apply: no_cover; exists B; [exists a|].
Qed.

Theorem mk2_10_8_chart_cover_carries_measure (mu : set X -> \bar R) (S : set X) :
  @mk2_has_countable_manifold_cover R n k chart_class A ->
  is_absolutely_continuous_measure mu (measure_restrict H A) -> H (S `\` A) = 0%E ->
  exists C : set (set X), countable C /\ (forall B, C B -> chart_class B) /\
    measure_almost_included H A (\bigcup_(B in C) B) /\
    measure_almost_included H S (\bigcup_(B in C) B) /\
    measure_almost_everywhere mu (\bigcup_(B in C) B).
Proof.
move=> [C [countable_C [smooth_C covers_A]]] continuous_mu null_S.
have measure_H := @hausdorff_measure_is_measure R X k.
exists C; split; first exact countable_C.
split; first exact smooth_C.
split; first exact covers_A.
split.
- apply: (measure_null_subset measure_H _ (measure_null_union measure_H null_S covers_A))=> x [Sx missing].
  case: (pselect (A x))=> Ax; [by right; split | by left; split].
apply: continuous_mu.
by rewrite /measure_restrict -setDE.
Qed.

End ComparisonHolderChartUnion.
