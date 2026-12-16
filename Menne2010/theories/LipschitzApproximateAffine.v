(** Menne (2010), Theorem 2.5(2), pp. 375–376.
    Apply the approximate differentiation formula to the countable
    Lipschitz sheets of (1). The affine sheets of a given model agree
    up to permutation by 2.2, so every representation has equal
    differentials at coincident base values.

    The base has positive dimension, as in the applications in
    3.15(7). Total functions represent the values on the indicated
    domains. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm Hom EuclideanLebesgueDimensions MeasureUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  LipschitzUP PartialMetricLipschitz ApproximateDifferentialUP CountingMeasure.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints
  AffineSheetRepresentation LipschitzSheets LipschitzSheetApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzApproximateAffine.
Variables (R : realType) (n m Q : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation H := (Hom (R_n R n.+1) (R_n R m)).
Variables (D : set X) (f : X -> M).

(** Source for [menne_strong_approximate_affine_at]: Menne (2010), 2.3
    and 2.5(2), pp. 374–376. An approximate affine model is strong
    when equal values at its base have equal linear parts in every
    representation by affine maps. *)
Definition menne_strong_approximate_affine_at (a : X) : Prop :=
  exists (v : 'I_Q -> Y) (F : 'I_Q -> H),
    menne_approximate_affine_model D f a (menne_affine_multiple_point v F) /\
    forall (w : 'I_Q -> Y) (G : 'I_Q -> H),
      (forall z, menne_affine_multiple_point w G z = menne_affine_multiple_point v F z) ->
      menne_equal_base_linear_parts w G.

(** Source for [menne_2_5_2_of_sheets]: Menne (2010), Theorem 2.5(2),
    p. 375. For any sheet family satisfying (1), the approximate affine
    function is the sum of the active affine sheet models. *)
Theorem menne_2_5_2_of_sheets (I : countType) (A : I -> set X) (u : I -> X -> Y) :
  measure_measurable Leb D ->
  (forall i, measure_measurable Leb (A i)) ->
  (forall i, is_metric_lipschitz (A i) (u i)) ->
  (forall x, D x -> forall y,
    @counting_measure R I [set i | A i x /\ u i x = y] =
    (menne_multiplicity (f x) y)%:R%:E) ->
  measure_almost_everywhere_on Leb D [set a |
    exists (e : 'I_Q -> I) (G : 'I_Q -> H),
      [ /\ injective e, [set i | A i a] = e @` setT,
        (forall j, has_approximate_differential NY (A (e j)) (u (e j)) a (G j)),
        menne_strong_approximate_affine_at a &
        menne_approximate_affine_model D f a
          (menne_affine_multiple_point (fun j => u (e j) a) G) ]].
Proof.
move=> meas_D meas_A lip_A count.
have h := @menne_sheet_approximate_affine_formula R n m Q I D f A u meas_D meas_A lip_A count.
have measure_L := euclidean_lebesgue_is_measure R n.+1.
apply: (measure_null_subset measure_L _ h)=> a [Da no_model].
split; first exact: Da.
move=> [e [G [inj_e [active [differential [strong model]]]]]].
apply: no_model; exists e, G; split=> //.
exists (fun j => u (e j) a), G; split; first exact: model.
move=> w F identical.
have [pr repr] := menne_affine_sheet_permutation identical.
move=> i j equal.
have [vi Fi] := repr i.
have [vj Fj] := repr j.
rewrite Fi Fj; apply: strong.
by rewrite -vi -vj.
Qed.

(** Source for [menne_2_5_2]: Menne (2010), Theorem 2.5(2), pp. 375–376.
    The existence assertion follows by taking the sheets from (1).
    The formula for any other family is available in
    [menne_2_5_2_of_sheets]. *)
Theorem menne_2_5_2 (L : R) :
  measure_measurable Leb D -> 0 <= L ->
  (forall x y, D x -> D y -> menne_matching_distance (f x) (f y) <= L * mdist x y) ->
  measure_almost_everywhere_on Leb D menne_strong_approximate_affine_at.
Proof.
move=> meas_D L0 lip.
have [h [sheet count]] := @menne_2_5_1 R n.+1 m Q D f L meas_D L0 lip.
pose I := [the countType of ((nat * nat * nat)%type : Type)].
pose A (i : I) := partial_function_domain (h i).
have total i x : exists y : Y, A i x -> partial_function_graph (h i) x y.
  case: (pselect (A i x))=> [[y hy]|outside].
  - by exists y.
  - by exists 0; move=> Ax; exfalso; exact: outside Ax.
pose F (i : I) := projT1 (choice (total i)).
have value i := projT2 (choice (total i)).
have lip_A i : is_metric_lipschitz (A i) (F i).
  have positive : 0 < L+1.
    by apply: lt_le_trans (ltr01 : 0 < (1 : R)) _; rewrite lerDr.
  exists (L+1); split; first exact: positive.
  split; first exact: ltW positive.
  move=> x y Ax Ay.
  have [_ lip_i] := (sheet i).1.
  apply: le_trans (@lip_i x y _ _ (value i x Ax) (value i y Ay)) _.
  by rewrite mulrDl mul1r lerDl mdist_ge0.
have count_A x : D x -> forall y,
    @counting_measure R I [set i | A i x /\ F i x = y] =
    (menne_multiplicity (f x) y)%:R%:E.
  move=> Dx y; rewrite -(count x y Dx).
  congr (@counting_measure R I _).
  apply/seteqP; split=> i; first by move=> [Ax <-]; exact: value.
  move=> graph; have Ax : A i x by exists y.
  by split=> //; exact: (partial_function_single_valued (value i x Ax) graph).
have all_good := @menne_2_5_2_of_sheets I A F meas_D (fun i => (sheet i).2.1) lip_A count_A.
apply: (measure_null_subset (euclidean_lebesgue_is_measure R n.+1) _ all_good).
move=> a [Da no_model]; split=> //.
by move=> [e [G [_ _ _ model _]]]; exact: no_model model.
Qed.

End LipschitzApproximateAffine.
