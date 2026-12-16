(** Simon (1983), Section 7, pp. 43 and 46, and the area
    formula in Section 8. Pull a weighted Hausdorff integral on an
    injective chart back to the base with the chart Jacobian.
    Federer 3.2.5(2) gives the formula with unit multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HausdorffMeasure EuclideanLebesgueDimensions LipschitzUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence SummableRealFunctionUP
  AreaExtendedFiniteMultiplicity AreaExtendedTransformIntegrands EuclideanJacobianMeasurable
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialDensityProduct
  MappingMultiplicity MappingMultiplicityLaws MappingChartMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartAreaPullback.
Variables (R : realType) (m n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R Y m).
Variables (f : X -> Y) (A : set X) (J : X -> R).

Theorem simon_7_1_chart_area_pullback (g : Y -> R) b :
  is_metric_lipschitz setT f -> measure_measurable L A ->
  (forall x y, A x -> A y -> f x = f y -> x = y) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian f) x (J x)%:E) ->
  is_measure_subset_integral H (f @` A) (real_total_integrand g) b <->
  is_measure_subset_integral L A (real_total_integrand (fun x => g (f x)*J x)) b.
Proof.
move=> lipschitz measurable_A injective_f jacobian.
have measure_H := @hausdorff_measure_is_measure R Y m.
have finite_fibres : measure_almost_everywhere H [set y | (@mapping_multiplicity R X Y f A y < +oo)%E].
  apply: (measure_almost_everywhere_mono measure_H _ (measure_almost_everywhere_true measure_H))=> y _.
  change ((@mapping_multiplicity R X Y f A y < +oo)%E).
  case: (pselect ((f @` A) y))=> on_chart.
  - by rewrite (@mapping_multiplicity_univalent_image R X Y A f y injective_f on_chart) ltry.
  - by rewrite ((@mapping_multiplicity_zero_iff R X Y f A y).2 on_chart) ltry.
have formula := @area_extended_finite_multiplicity_transform R m n f A lipschitz measurable_A
  finite_fibres (fun y => (g y)%:E) b.
have target y a : partial_function_graph (area_extended_target_integrand f A (fun w => (g w)%:E)) y a <->
  partial_function_graph (partial_function_zero_extension (0:extended_real_line R) (f @` A) (real_total_integrand g)) y a.
  apply: (iff_trans (@univalent_multiplicity_weight_graph R X Y A f (fun w => (g w)%:E) injective_f y a)).
  case: (pselect ((f @` A) y))=> on_chart.
  - by rewrite !(partial_function_zero_extension_on _ _ _ on_chart) real_total_integrand_graph.
  - by rewrite !partial_function_zero_extension_off.
have source x a : partial_function_graph (area_extended_source_integrand f A (fun y => (g y)%:E)) x a <->
  partial_function_graph (partial_function_zero_extension (0:extended_real_line R) A
    (real_total_integrand (fun y => g (f y)*J y))) x a.
  rewrite /area_extended_source_integrand.
  case: (pselect (A x))=> Ax.
  - rewrite !(partial_function_zero_extension_on _ _ _ Ax) real_total_integrand_graph.
    rewrite partial_density_product_graph; split.
    + move=> [u [v [u_value [v_value uv]]]].
      have u_eq : (g (f x))%:E = u := u_value.
      have v_eq := partial_function_single_valued (jacobian x Ax) v_value.
      by rewrite EFinM u_eq v_eq.
    + move=> <-; exists (g (f x))%:E, (J x)%:E.
      by split; first reflexivity; split; [exact: jacobian | rewrite EFinM].
  - by rewrite !partial_function_zero_extension_off.
split=> integral.
- have transformed := formula.2 (measure_integral_graph_equivalent (fun y a => iff_sym (target y a)) integral).
  exact: measure_integral_graph_equivalent source transformed.
- have transformed := formula.1 (measure_integral_graph_equivalent (fun x a => iff_sym (source x a)) integral).
  exact: measure_integral_graph_equivalent target transformed.
Qed.
End ChartAreaPullback.
