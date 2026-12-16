(** Kolasiński, standing sheet data and Lemma 9.15. Choose Menne's
    countable sheets, extend them with the same Lipschitz bound, and
    remove the null sets where the extensions lack a differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions CountingMeasure CoveringFamilyUP MetricBoundedClosureLaws
  LipschitzUP LipschitzBasic NormDifferentialUP Rademacher.
From Menne2010 Require Import MultiplePoints MatchingMetric LipschitzSheets.
From Menne2012 Require Import Approximation315ExtendedSheets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetSelection.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Variables (A : set (X k)) (f : X k -> MP) (Lip : R).

Theorem mk2_9_15_choose_differentiable_sheets :
  measure_measurable Leb A -> metric_set_bounded A -> 0 <= Lip ->
  (forall x y, A x -> A y -> menne_matching_distance (f x) (f y) <= Lip*mdist x y) ->
  exists (B D : J -> set (X k)) (u : J -> X k -> X l),
    (forall a, D a `<=` B a /\ Leb (B a `\` D a) = 0%E /\ metric_set_bounded (D a) /\ measure_measurable Leb (D a)) /\
    (forall a x, D a x -> norm_differentiable_at (N k) (N l) setT (u a) x) /\
    (forall a, is_metric_lipschitz_bound setT (u a) Lip) /\
    (forall a x, B a x -> A x /\ menne_qpoint_support (f x) (u a x)) /\
    (forall x y, A x -> @counting_measure R J [set a | B a x /\ u a x = y] = (menne_multiplicity (f x) y)%:R%:E).
Proof.
move=> measured_A bounded_A Lip0 lip.
have [B [u [measured_B lip_u raw counts]]] := @menne_3_15_extended_sheets R k l Q A f Lip measured_A Lip0 lip.
have measure_Leb := @euclidean_lebesgue_is_measure R k.
pose good a := [set x : X k | norm_differentiable_at (N k) (N l) setT (u a) x].
pose D a := B a `&` good a.
have chart a x : B a x -> A x /\ menne_qpoint_support (f x) (u a x).
  exact: raw a x.
have null a : Leb (~` good a) = 0%E.
  exact: (@federer_3_1_6 R k l (u a) (metric_lipschitz_of_bound (lip_u a))).
have measurable_good a : measure_measurable Leb (good a).
  have measurable_bad := measure_null_measurable measure_Leb (null a).
  by have complement := measure_measurable_complement measurable_bad; rewrite setCK in complement.
exists B, D, u; split; last first.
  split; first by move=> a x [_ differentiable].
  split; first exact lip_u.
  split; first exact chart.
  exact counts.
move=> a; split; first by move=> x [].
split.
- apply: (measure_null_subset measure_Leb _ (null a))=> x [Bx no_D] good_x.
  by apply: no_D; split.
split.
- apply: (metric_bounded_subset _ bounded_A)=> x [Bx _].
  exact: (chart a x Bx).1.
change (measure_measurable Leb (B a `&` good a)).
exact: (@measure_measurable_intersection R (X k) Leb measure_Leb (B a) (good a)
  (measured_B a) (measurable_good a)).
Qed.

End DecaySheetSelection.
