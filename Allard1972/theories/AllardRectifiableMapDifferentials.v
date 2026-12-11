(** Allard (1972), 2.8(6), p. 429. For a globally Lipschitz map
    with an ordinary differential on the source, Federer 3.2.16
    identifies the derivative on the approximate tangent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP CoveringFamilyUP LipschitzUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialMetricLipschitz
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RectifiableSetUP MeasureApproximateTangentUP MeasureApproximateDifferentialUniqueness
  AmbientApproximateDifferentialRestriction MeasureApproximateJacobian PartialExteriorNormUP.
From Allard Require Import AllardRectifiableMapTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section RectifiableMapDifferentials.
Variables (R : realType) (k n m : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation HX := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Variables (E : set X) (F : X -> Y) (D : X -> Hom (R_n R n) (R_n R m)).
Local Notation Z := (F @` E).
Local Notation f := (partial_function_source_restrict E (partial_function_total F)).
Local Notation tan_x x := (measure_approximate_tangent_cone (inner_norm_real_norm (IP n))
  (measure_restrict HX E) k x).
Local Notation tan_y y := (measure_approximate_tangent_cone (inner_norm_real_norm (IP m))
  (measure_restrict HY Z) k y).
Local Notation DF x := (partial_function_source_restrict (tan_x x) (partial_function_total (D x))).
Hypothesis derivative : forall x, E x ->
  has_norm_differential (inner_norm (IP n)) (inner_norm (IP m)) setT F x (D x).

Lemma allard_2_8_6_a_tangent_jacobian x j :
  E x -> (partial_function_graph (measure_approximate_jacobian (measure_restrict HX E) k k f) x j <->
    is_partial_exterior_norm k (DF x) j).
Proof.
move=> Ex.
have ambient := @ambient_differential_restricted_approximate_graph R (R_n R n) (R_n R m)
  (inner_norm (IP n)) (inner_norm (IP m)) (inner_norm_real_norm (IP n))
  (inner_norm_real_norm (IP m)) HX k E F x (D x) (@hausdorff_measure_is_measure R X k) (@derivative x Ex).
rewrite measure_approximate_jacobian_graph.
split.
- move=> [A [approximate exterior]].
  by rewrite -(measure_approximate_differential_unique approximate ambient).
- by move=> exterior; exists (DF x).
Qed.

Theorem allard_2_8_6_b_differentiable :
  is_measure_m_rectifiable HX k E -> measure_measurable HX E -> is_metric_lipschitz setT F ->
  measure_almost_everywhere_on HY Z [set y | forall x, E x -> F x = y ->
    tan_y y = [set D x v | v in tan_x x]].
Proof.
move=> rect_E meas_E lip_F.
have hx := @hausdorff_measure_is_measure R X k.
have hy := @hausdorff_measure_is_measure R Y k.
have source := @allard_2_8_6_b_lipschitz R k n m E F rect_E meas_E lip_F.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono hy _ ((measure_almost_everywhere_on_implication _ _ _).1 source)).
move=> y all_good Zy x Ex xy.
have [A [approximate [range_A _]]] := all_good Zy x Ex xy.
have ambient := @ambient_differential_restricted_approximate_graph R (R_n R n) (R_n R m)
  (inner_norm (IP n)) (inner_norm (IP m)) (inner_norm_real_norm (IP n))
  (inner_norm_real_norm (IP m)) HX k E F x (D x) hx (@derivative x Ex).
have same := measure_approximate_differential_unique approximate ambient.
rewrite -range_A same.
apply/seteqP; split.
- by move=> z [v [hv hvz]]; exists v.
- by move=> z [v hv hvz]; exists v; split.
Qed.

End RectifiableMapDifferentials.
