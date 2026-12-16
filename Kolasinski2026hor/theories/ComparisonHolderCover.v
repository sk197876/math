(** Santilli (2019), proof of Theorems 5.4 and 5.6, pp. 1043–1045,
    used in Kolasiński, Theorem 10.8. Preserve the same
    fixed Hölder exponent through the chart cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP RectifiableSetUP RectifiableManifoldCoverUP
  RectifiableManifoldCharacterisation CountableDefaultEnumeration HausdorffMeasure MeasureUP MeasureBasic
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAbsoluteContinuity.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import SupportRectifiability ComparisonHolderChartUnion ComparisonHolderLocalCover
  ComparisonHolderManifoldCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHolderCover.
Variables (R : realType) (m l k : nat).
Variable alpha : R.
Local Notation n := (m+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R X m).
Local Notation holder := (fun B => @mk2_is_holder_submanifold R n m B k alpha).
Local Notation rect A := (is_countably_measure_m_rectifiable H m A).
Local Notation cover A := (@mk2_has_countable_manifold_cover R n m holder A).
Local Notation approximate A := [set z | @santilli_3_8_at_dimension R n m k alpha A z].
Local Notation approximate_ae A := (measure_almost_everywhere_on H A (approximate A)).

Lemma mk2_10_8_finite_holder_cover (A : set X) :
  (0 < m)%N -> (0 < l)%N -> 0 < alpha < 1 -> measure_measurable H A -> (H A < +oo)%E -> rect A ->
  approximate_ae A -> cover A.
Proof.
move=> m0 l0 alpha_range measured finite rectifiable all_approx.
have [F [countable_F class_F covered]] := (@federer_3_2_29 R n m A).1 rectifiable.
have [M [each_M exhaust_M]] := @countable_default_enumeration [the choiceType of set X] F set0 countable_F.
have class_M j : @is_euclidean_submanifold R n m 1 (M j).
  by case: (each_M j)=> [FM|->]; [exact: class_F|move=> a []].
have inside : (\bigcup_(B in F) B) `<=` \bigcup_j (A `&` M j) `|` (~` A).
  move=> z [B FB Bz]; case: (pselect (A z))=> Az; last by right.
  have [j same] := exhaust_M B FB.
  by left; exists j=> //; rewrite same; split.
have cover_A : measure_almost_included H A (\bigcup_j (A `&` M j)).
  apply: (@measure_null_subset R X H (@hausdorff_measure_is_measure R X m) _ _ _ covered).
  move=> z [Az outside]; split; first exact Az.
  by move=> in_F; case: (inside z in_F); [exact: outside|move=> not_A; exact: not_A Az].
apply: (@mk2_10_8_join_chart_covers R n m nat holder A (fun j => A `&` M j) cover_A)=> j.
exact: (@mk2_10_8_holder_cover_manifold_intersection R m l k alpha A (M j) m0 l0 alpha_range (class_M j) measured finite all_approx).
Qed.

Variables (U A : set X).

Theorem mk2_10_8_holder_cover :
  (0 < m)%N -> (0 < l)%N -> 0 < alpha < 1 -> open U -> A `<=` U -> measure_measurable H A -> rect A ->
  (forall K, compact K -> K `<=` U -> (H (A `&` K) < +oo)%E) -> approximate_ae A -> cover A.
Proof.
move=> m0 l0 alpha_range.
exact: (@mk2_10_8_locally_finite_holder_cover R n m k alpha U A (fun B => @mk2_10_8_finite_holder_cover B m0 l0 alpha_range)).
Qed.

Theorem mk2_10_8_holder_cover_measure (mu : set X -> \bar R) (S : set X) :
  (0 < m)%N -> (0 < l)%N -> 0 < alpha < 1 -> open U -> A `<=` U -> measure_measurable H A -> rect A ->
  (forall K, compact K -> K `<=` U -> (H (A `&` K) < +oo)%E) -> approximate_ae A ->
  is_absolutely_continuous_measure mu (measure_restrict H A) -> H (S `\` A) = 0%E ->
  exists C : set (set X), countable C /\ (forall B, C B -> holder B) /\
    measure_almost_included H A (\bigcup_(B in C) B) /\
    measure_almost_included H S (\bigcup_(B in C) B) /\
    measure_almost_everywhere mu (\bigcup_(B in C) B).
Proof.
move=> m0 l0 alpha_range open_U within measured rectifiable local_finite all_approx.
exact: (mk2_10_8_chart_cover_carries_measure (mk2_10_8_holder_cover m0 l0 alpha_range open_U within measured rectifiable local_finite all_approx)).
Qed.

End ComparisonHolderCover.
