(** Kolasiński, Lemma 9.3. Apply the carrier conclusions to the
    support graph of the multiple point map, using the sheet counts. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanRectangularAdjoint HausdorffMeasure LipschitzUP
  RectifiableSetUP RectifiableTangentPlaneUP MeasureUP MeasureRestriction MeasureAlmostUP
  CountingMeasure CountingFinitePredicate NonnegativeSum NonnegativeSumProduct.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ActiveSheetCount.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier DecaySheetUnion ComparisonSheetCarrier
  ComparisonSheetCarrierTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonMultiplePointCarrier.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (A : set (X k)) (f : X k -> MP) (D : J -> set (X k)) (u : J -> X k -> X l) (Lip : R).
Local Notation N := (@mk2_9_15_sheet_carrier R k l Q p q A f).
Local Notation count := (@counting_measure R J).

Theorem mk2_9_3_multiple_point_carrier_geometry :
  mk2_8_2_projections T p q -> measure_measurable Leb A ->
  (forall a, measure_measurable Leb (D a) /\ is_metric_lipschitz_bound setT (u a) Lip) ->
  (forall a x, D a x -> A x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, A x -> count [set a | D a x /\ u a x = y] = (menne_multiplicity (f x) y)%:R%:E) ->
  [ /\ measure_measurable HK N,
    (forall K, compact K -> is_measure_m_rectifiable HK k (N `&` K)) &
    measure_almost_everywhere_on HK N (is_m_dimensional_approximate_tangent k (measure_restrict HK N)) ].
Proof.
move=> frame measured_A sheets charts counts.
have permits a : D a `<=` A /\ measure_measurable Leb (D a).
  split; last exact: (sheets a).1.
  by move=> x Dx; exact: (charts a x Dx).1.
have total x : A x -> count [set a | D a x] = Q%:R%:E.
  move=> Ax.
  have [e [inj_e [image _]]] := @menne_active_sheet_count R (X l) J Q
    [set a | D a x] (fun a => u a x) (f x) (fun y => counts x y Ax).
  rewrite image counting_measure_sum nonnegative_sum_injective_image; last first.
  - by move=> j _; rewrite lee_fin ler01.
  - by move=> a b _ _; exact: inj_e.
  by rewrite -counting_measure_sum counting_finite_whole card_ord.
rewrite (@mk2_9_15_sheet_carrier_is_union R k l Q J p q A f D u charts counts).
have lips j := (sheets j).2.
have [measured _ _] := @mk2_9_3_carrier_measurable_and_rectifiable R k l Q J T p q A D u Lip
  frame measured_A permits lips total.
split; first exact measured.
- move=> K compact_K.
  exact: (@mk2_9_3_local_carrier_rectifiable R k l Q J T p q A D u Lip K frame measured_A permits lips total compact_K).
exact: (@mk2_9_3_local_carrier_tangent_planes R k l Q J T p q A D u Lip frame measured_A permits lips total).
Qed.

End ComparisonMultiplePointCarrier.
