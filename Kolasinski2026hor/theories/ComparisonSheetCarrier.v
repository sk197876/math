(** Kolasiński, Lemma 9.3. The union of the sheet graphs is
    Hausdorff measurable and is rectifiable over each measurable
    base set of finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue LipschitzUP LipschitzBasic LipschitzMeasurableImages
  EuclideanLipschitzRectifiableImage CountablyRectifiableUnions RectifiableSetUP MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure MeasureUP MeasureBasic MeasureCountableClosure MeasureRectifiableSubset MeasureFiniteClosure
  CountingMeasure EuclideanRectangularAdjoint.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonSheetCarrierMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetCarrier.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation projection := (fun z : X n => (p z : X k)).
Variables (A : set (X k)) (D : J -> set (X k)) (u : J -> X k -> X l) (Lip : R).
Local Notation chart t := (fun x : X k => (j x+i (u t x):X n)).
Local Notation carrier := (\bigcup_t (chart t @` D t)).
Local Notation count := (@counting_measure R J).

Theorem mk2_9_3_carrier_measurable_and_rectifiable :
  mk2_8_2_projections T p q -> measure_measurable Leb A ->
  (forall t, D t `<=` A /\ measure_measurable Leb (D t)) ->
  (forall t, is_metric_lipschitz_bound setT (u t) Lip) ->
  (forall x, A x -> count [set t | D t x] = Q%:R%:E) ->
  [ /\ measure_measurable HK carrier, is_countably_m_rectifiable k carrier &
    forall B, measure_measurable Leb B -> (Leb B < +oo)%E ->
      measure_measurable HK (carrier `&` (projection @^-1` B)) /\
      is_measure_m_rectifiable HK k (carrier `&` (projection @^-1` B)) ].
Proof.
move=> frame measured_A domains lips multiplicity.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have chart_lip t := metric_lipschitz_of_bound (mk2_9_3_sheet_chart_lipschitz frame (lips t)).
have measured t S : measure_measurable Leb S -> measure_measurable HK (chart t @` S).
  exact: euclidean_lipschitz_measurable_image (chart_lip t).
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have base t x : p (chart t x) = x by rewrite (linD (hom_linear p)) pj pi0 addr0.
have crop B : carrier `&` (projection @^-1` B) = \bigcup_t (chart t @` (D t `&` B)).
  apply/seteqP; split.
  - move=> z [[t _ [x Dx <-]] Bx]; exists t=> //; exists x=> //.
    split; first exact Dx.
    by change (B (p (chart t x))) in Bx; rewrite base in Bx.
  move=> z [t _ [x [Dx Bx] <-]]; split; first by exists t=> //; exists x.
  by change (B (p (chart t x))); rewrite base.
have countably_rectifiable : is_countably_m_rectifiable k carrier.
  apply: countably_rectifiable_countable_union (countableP _) _=> t _.
  apply: euclidean_lipschitz_image_countably_rectifiable.
  move: (chart_lip t)=> [C [C0 bound]]; exists C; split; first exact C0.
  apply: (@metric_lipschitz_bound_restrict R (X k) (X n) setT (D t) (chart t) C _ bound).
  by move=> x _.
split; first exact: (measure_measurable_countable_union measure_H (countableP _) (fun t _ => measured t (D t) (domains t).2)).
- exact: countably_rectifiable.
move=> B measured_B finite_B; split.
- rewrite crop; apply: (@measure_measurable_countable_union R (X n) J HK measure_H setT _ (countableP _))=> t _.
  exact: measured t (D t `&` B) (measure_measurable_intersection measure_Leb (domains t).2 measured_B).
split.
- split; first exact measure_H.
  exists carrier; split; first exact countably_rectifiable.
  apply: (measure_null_subset measure_H _ (measure_empty measure_H)).
  by move=> z [[Cz _] not_C]; exact: not_C Cz.
have bound := @mk2_9_3_sheet_carrier_mass_bound R k l Q J T p q Lip A D u B
  frame measured_A measured_B domains lips multiplicity.
have finite_AB : (Leb (A `&` B) < +oo)%E.
  exact: le_lt_trans (measure_mono measure_Leb (fun x (hx : (A `&` B) x) => hx.2)) finite_B.
have AB0 : (0 <= Leb (A `&` B))%E := measure_nonnegative measure_Leb _.
have finite_num : Leb (A `&` B) \is a fin_num by rewrite (ge0_fin_numE AB0).
apply: le_lt_trans bound _.
by rewrite -(fineK finite_num) -!EFinM ltry.
Qed.

End ComparisonSheetCarrier.
