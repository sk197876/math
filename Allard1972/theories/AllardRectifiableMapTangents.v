(** Allard (1972), proof of 2.8(6)(b), p. 429, in the
    globally Lipschitz case. Federer 3.2.22(1) gives the tangent
    image or a zero Jacobian almost everywhere on the source.
    Remove the images of both exceptional sets before asserting
    the identity at every point of each remaining fibre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  LipschitzUP LipschitzBasic NormMetricScaleContinuity CoveringFamilyUP PartialFunctionUP
  PartialFunctionBasic PartialFunctionExtensionUP PartialFunctionSourceRestriction PartialMetricLipschitz
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureCountableClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction HausdorffMeasure HausdorffClosedCoverAgreement HausdorffLipschitzImages
  HausdorffLipschitzSourceFibres BorelRegularMeasureUP TopologicalBorel
  RectifiableSetUP FiniteMeasureRectifiableImages RectifiableCompactChartsUP RectifiableCompactCharts
  RectifiableCoareaImage RectifiableCoareaImageUP RectifiableZeroJacobianImage
  MeasureApproximateDifferentialUP MeasureApproximateTangentUP MeasureApproximateJacobian
  NonnegativePartialRealExtension PartialExteriorNormUP RectifiableTangentPlaneUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RectifiableMapTangents.
Variables (R : realType) (k n m : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation HX := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Variables (E : set X) (F : X -> Y).
Local Notation Z := (F @` E).
Local Notation f := (partial_function_source_restrict E (partial_function_total F)).
Hypotheses (rect_E : is_measure_m_rectifiable HX k E) (meas_E : measure_measurable HX E)
  (lip_F : is_metric_lipschitz setT F).

Lemma allard_2_8_6_image_measurable : measure_measurable HY Z.
Proof.
have hx := @hausdorff_measure_is_measure R X k.
have hy := @hausdorff_measure_is_measure R Y k.
have [L [_ bound]] := lip_F.
have two : 1 < (2:R) by rewrite ltr1n.
have [K [psi hK]] := @federer_3_2_18 R k n 2 E rect_E meas_E two.
pose C i := F @` (psi i @` K i).
pose D := \bigcup_i C i.
have sub_D : D `<=` Z.
  move=> y [i _ [x hx_i <-]].
  by exists x; [exact: (hK.1 i).2 x hx_i |].
have compact_C i : compact (C i).
  have p := rectifiable_chart_global_bound (hK.1 i).1.
  have cp := metric_fixed_lipschitz_continuous p.1 (fun x y => p.2 x y Logic.I Logic.I).
  have cF := metric_fixed_lipschitz_continuous bound.1 (fun x y => bound.2 x y Logic.I Logic.I).
  apply: (continuous_compact (continuous_subspaceT cF)).
  exact: (continuous_compact (continuous_subspaceT cp) (rectifiable_chart_compact (hK.1 i).1)).
have meas_D : measure_measurable HY D.
  apply: (measure_measurable_countable_union hy); first exact: countableP.
  move=> i _.
  apply: (borel_regular_borel_measurable hy (@hausdorff_measure_borel_regular R Y k)).
  exact: closed_borel_set (compact_closed (@metric_hausdorff R Y) (compact_C i)).
pose bad := E `\` (\bigcup_i psi i @` K i).
have bad_null : HX bad = 0%E := hK.2.2.
have bound_bad := @hausdorff_lipschitz_image_bound R X Y F L k bound bad.
rewrite bad_null mule0 in bound_bad.
have sub_bad : (Z `\` D) `<=` F @` bad.
  move=> y [[x Ex <-] outside].
  exists x=> //; split=> //; move=> [i _ Xi].
  by apply: outside; exists i=> //; exists x.
have null_bad := le_trans (measure_mono hy sub_bad) bound_bad.
have nullE : HY (Z `\` D) = 0%E.
  by apply/eqP; rewrite eq_le null_bad (measure_nonnegative hy _).
have unionE : Z = D `|` (Z `\` D).
  apply/seteqP; split=> y.
  - by move=> hy'; have [in_D|not_D] := pselect (D y); [left | right].
  - by move=> [in_D|[in_Z _]]; [exact: sub_D y in_D |].
have meas_null := @measure_null_measurable R Y HY hy (Z `\` D) nullE.
rewrite unionE.
exact (@measure_measurable_union R Y HY hy D (Z `\` D) meas_D meas_null).
Qed.

Theorem allard_2_8_6_b_lipschitz :
  measure_almost_everywhere_on HY Z [set y | forall x, E x -> F x = y ->
    exists d : partial_function (R_n R n) (R_n R m),
      is_measure_approximate_differential (inner_norm (IP m))
        (inner_norm_real_norm (IP n)) (measure_restrict HX E) k f x d /\
      partial_function_range d = measure_approximate_tangent_cone
        (inner_norm_real_norm (IP m)) (measure_restrict HY Z) k y /\
      is_m_dimensional_approximate_tangent k (measure_restrict HY Z) y].
Proof.
have hx := @hausdorff_measure_is_measure R X k.
have hy := @hausdorff_measure_is_measure R Y k.
have lip_E : is_metric_lipschitz E F.
  have [L [L0 lip]] := lip_F.
  by exists L; split=> //; split; [exact: lip.1 | move=> x y _ _; exact: lip.2 x y Logic.I Logic.I].
have rect_Z := hausdorff_measure_rectifiable_lipschitz_image lip_E rect_E.
have meas_Z := allard_2_8_6_image_measurable.
have inside x : E x -> Z (F x) by move=> Ex; exists x.
have source := @rectifiable_coarea_image_almost R k n k m E Z F rect_E meas_E rect_Z meas_Z lip_F inside.
have fibres := @hausdorff_lipschitz_source_almost_full_fibres R X Y k E F _ lip_E source.
pose apJ := measure_approximate_jacobian (measure_restrict HX E) k k f.
have sign x j : partial_function_graph apJ x j -> 0 <= j.
  exact: (@measure_approximate_jacobian_nonnegative R n m (measure_restrict HX E) k k f x j).
have [J [J0 extension]] := nonnegative_partial_real_extension sign.
have critical := @rectifiable_zero_intrinsic_jacobian_image_null R k n m E Z F J
  rect_E meas_E rect_Z meas_Z lip_F inside J0 extension.
have away : measure_almost_everywhere HY (~` (F @` [set x | E x /\ J x = 0])).
  by rewrite /measure_almost_everywhere setCK.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono hy _ (measure_almost_everywhere_and hy fibres away)).
move=> y [good outside] _ x Ex xy.
have [d [j [ad [norm_d [j_zero|[range_d tan_d]]]]]] := good x Ex xy.
- exfalso; apply: outside; exists x=> //; split=> //.
  rewrite -j_zero; apply: extension.
  by apply/measure_approximate_jacobian_graph; exists d.
- by exists d; split=> //; rewrite -xy.
Qed.

End RectifiableMapTangents.
