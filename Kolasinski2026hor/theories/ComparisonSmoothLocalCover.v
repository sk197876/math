(** Kolasiński, Lemma 10.13(2). Pass from the finite-measure chart
    argument to a locally finite set by an open exhaustion inside U. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric CoveringFamilyUP MetricClosedBalls
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP TopologicalBorel RectifiableSetUP CountablyMeasureRectifiableOperations FiniteInnerSmoothSubmanifoldUP.
From Allard Require Import AllardLocalVarifoldOpenRestriction.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import SupportRectifiability ComparisonChartLocalization ComparisonSmoothChartUnion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSmoothLocalCover.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R X m).
Local Notation smooth := (@is_euclidean_smooth_submanifold R n m).
Local Notation cover B := (@mk2_has_countable_manifold_cover R n m smooth B).
Local Notation approximate B k := ([set z : X | @santilli_3_8_at_dimension R n m k (1/2) B z]).
Variables (U A : set X).

Theorem mk2_10_13_locally_finite_smooth_cover :
  (forall B : set X, measure_measurable H B -> (H B < +oo)%E ->
    is_countably_measure_m_rectifiable H m B ->
    (forall k, (0 < k)%N -> measure_almost_everywhere_on H B (approximate B k)) -> cover B) ->
  open U -> A `<=` U -> measure_measurable H A -> is_countably_measure_m_rectifiable H m A ->
  (forall K, compact K -> K `<=` U -> (H (A `&` K) < +oo)%E) ->
  (forall k, (0 < k)%N -> measure_almost_everywhere_on H A (approximate A k)) -> cover A.
Proof.
move=> finite_cover open_U A_U measured_A rect_A local_finite approx_A.
have [K [O [compact_K open_O _ exhaust]]] := @open_set_compact_exhaustion R n U open_U.
pose F j := A `&` O j.
have measure_H := @hausdorff_measure_is_measure R X m.
have regular_H := @hausdorff_measure_borel_regular R X m.
have measured_O j : measure_measurable H (O j).
  exact: (@borel_regular_borel_measurable R X H measure_H regular_H (O j) (open_borel_set (open_O j).1)).
have finite_F j : (H (F j) < +oo)%E.
  have sub_F : F j `<=` A `&` K j by move=> z [Az Oz]; split=> //; exact: (open_O j).2 z Oz.
  exact: le_lt_trans (measure_mono measure_H sub_F) (local_finite _ (compact_K j).1 (compact_K j).2).
have inside j : F j `<=` A by move=> z [Az _].
have approx_F j k (k0 : (0 < k)%N) : measure_almost_everywhere_on H (F j) (approximate (F j) k).
  apply: (@measure_null_subset R X H measure_H _ _ _ (approx_A k k0)).
  move=> z [[Az Oz] missing]; split; first exact Az.
  move=> original; apply: missing.
  have around : nbhs z (O j) by have h := (open_O j).1; rewrite openE in h; exact: h z Oz.
  have [d d0 ball] := (metricType_numDomainType.nbhs_mdistP z _).1 around.
  apply: (@mk2_10_13_approximate_set_agrees_on_neighbourhood R n m k (1/2) d A (F j) z d0 _ original).
  move=> y near; split; last by case.
  by move=> Ay; split=> //; exact: ball y near.
have covered : measure_almost_included H A (\bigcup_j F j).
  have all_in : A `<=` \bigcup_j F j.
    move=> z Az; have [j _ Oz] := exhaust z (A_U z Az).
    by exists j; split.
  have none : A `\` (\bigcup_j F j) = set0 by apply/seteqP; split=> z // [Az absent]; exact: absent (all_in z Az).
  by rewrite /measure_almost_included none (measure_empty measure_H).
apply: (@mk2_10_13_join_smooth_chart_covers R n m nat A F covered)=> j.
apply: (finite_cover (F j) (measure_measurable_intersection measure_H measured_A (measured_O j)) (finite_F j)).
- exact: (@countably_measure_rectifiable_subset R X H m A (F j) (inside j) rect_A).
exact: (approx_F j).
Qed.

End ComparisonSmoothLocalCover.
