(** Allard (1972), 2.8(6)(a), p. 429, on a finite measurable
    rectifiable source and for a globally Lipschitz map. Apply
    Federer 3.2.20 to the part over B. The tangent Jacobian computed
    on this part agrees almost everywhere with the Jacobian on the
    original rectifiable source. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  ExtendedRealOrderTopology CoveringFamilyUP LipschitzUP PartialFunctionUP
  PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionExtensionality PartialMappingMultiplicity
  PartialZeroExtension HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence RectifiableSetUP MeasureRectifiableSubset
  MeasureApproximateJacobian RectifiableAreaIntegrands RectifiableAreaFormula
  RectifiableSubsetApproximateData RectifiableApproximateJacobianValues ProjectionAreaJacobianIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section RectifiableMapArea.
Variables (R : realType) (k n m : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation HX := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Variables (E B : set X) (F : X -> Y).
Local Notation f W := (partial_function_source_restrict W (partial_function_total F)).
Local Notation J W := (extended_measure_approximate_jacobian (measure_restrict HX W) k k (f W)).
Local Notation multiplicity := (@partial_mapping_multiplicity R _ _ (f B)).

Theorem allard_2_8_6_a_lipschitz a :
  is_measure_m_rectifiable HX k E -> measure_measurable HX E ->
  measure_measurable HX B -> B `<=` E -> is_metric_lipschitz setT F ->
  (is_measure_subset_integral HX B (J E) a <->
   is_measure_integral HY (partial_function_total (fun y => (multiplicity y : extended_real_line R))) a).
Proof.
move=> rect_E meas_E meas_B B_E lip_F.
have measure_X := @hausdorff_measure_is_measure R X k.
have rect_B := @measure_rectifiable_subset R X HX k E B B_E rect_E.
have compare := @rectifiable_subset_approximate_data_agreement R k n m E B F k rect_E meas_E meas_B B_E lip_F.
have values := @rectifiable_approximate_jacobian_values_almost R k n m k E F rect_E meas_E lip_F.
have dom : partial_function_domain (f B) = B.
  by rewrite partial_function_source_restrict_domain partial_function_total_domain setIT.
pose zero := (0 : extended_real_line R).
pose extend J' := partial_function_zero_extension zero B J'.
have ae : measure_almost_equal HX (extend (J E)) (extend (J B)).
  have common := measure_almost_everywhere_and measure_X
    ((measure_almost_everywhere_on_implication _ _ _).1 compare)
    ((measure_almost_everywhere_on_implication _ _ _).1 values).
  apply: (measure_almost_everywhere_mono measure_X _ common).
  move=> x [agree value]; case: (pselect (B x))=> inside.
  - have h := (agree inside).2.
    have [v hv] := value (B_E x inside).
    have graph_v := (measure_approximate_jacobian_graph _ _ _ _ _ _).2 hv.
    exists v%:E; split.
    + apply/(partial_function_zero_extension_on _ _ _ inside); by exists v.
    + apply/(partial_function_zero_extension_on _ _ _ inside); exists v; split=> //.
      exact: (h v).1 graph_v.
  - exists zero; split; apply/(partial_function_zero_extension_off _ _ _ inside); reflexivity.
have area := @rectifiable_area_global_extension R k n m B F rect_B meas_B lip_F (fun _ => 1) a.
rewrite /rectifiable_area_source_integrand (partial_zero_density_unit_source _ dom) in area.
have target : rectifiable_area_target_integrand (f B) (fun _ => 1) =
    partial_function_total (fun y => (multiplicity y : extended_real_line R)).
  apply: partial_function_graph_extensionality=> y v.
  change ((1*multiplicity y : extended_real_line R) = v <-> multiplicity y = v).
  by rewrite mul1e.
rewrite target in area.
split.
- move=> source; apply: area.1.
  exact: (measure_integral_almost_equal measure_X source ae).
- move=> destination; have source := area.2 destination.
  exact: (measure_integral_almost_equal measure_X source (measure_almost_equal_sym ae)).
Qed.

End RectifiableMapArea.
