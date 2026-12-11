(** Allard (1972), 3.5(3), pp. 432–433. For the varifold
    of one finite rectifiable carrier, the area formula
    counts the points of each fibre of the linear map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  EuclideanLinearJacobian CoveringFamilyUP LipschitzUP NormDifferentialUP BorelFunctionUP RealMetricBackground
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialMappingMultiplicity
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostEquality MeasureIntegralUP MeasureIntegralAlmostEquality MeasureSubsetIntegral RestrictedIntegralIdentity
  RectifiableSetUP MeasureRectifiableSubset MeasureApproximateJacobian
  ExtendedRealOrderTopology SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardSetVarifold
  AllardRectifiableMapArea AllardLinearTangentJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section LinearCarrierArea.
Variables (R : realType) (k n m : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation HX := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Variables (A : set X) (L : Hom E (R_n R m)).
Local Notation f := (partial_function_source_restrict A (partial_function_total (L : X -> Y))).
Local Notation J := (fun z : GB => euclidean_linear_jacobian k (hom_comp L (set_val z.2 : Hom E E))).
Local Notation jac := (extended_measure_approximate_jacobian (measure_restrict HX A) k k f).
Local Notation count := (@partial_mapping_multiplicity R _ _ f).

Theorem allard_3_5_3_linear_carrier_area a :
  (k <= n)%N -> is_measure_m_rectifiable HX k A -> measure_measurable HX A ->
  norm_bounded_linear (inner_norm (IP n)) (inner_norm (IP m)) L ->
  is_metric_lipschitz setT (L : X -> Y) -> is_borel_function (J : GB -> real_line_metric R) ->
  (is_measure_integral (set_varifold A) (real_total_integrand J) a <->
   is_measure_integral HY (partial_function_total (fun y => (count y : extended_real_line R))) a).
Proof.
move=> dimension rect_A meas_A bounded lip_L borel_J.
have measure_H := @hausdorff_measure_is_measure R X k.
have measure_A := measure_restrict_is_measure measure_H A.
have local_rect : @is_locally_rectifiable_set R n k A.
  split; first exact: meas_A.
  move=> K _; apply: measure_rectifiable_subset rect_A.
  by move=> x [].
have tangent := @set_approximate_tangent_plane_ae R n k A local_rect.
have agreement : measure_almost_equal (measure_restrict HX A) (set_tangent_integrand A J) jac.
  apply: (measure_null_subset measure_H _ tangent)=> x [Ax disagree]; split=> //.
  move=> [S plane]; apply: disagree; exists (J (x,S))%:E; split.
  - by exists S.
  - exists (J (x,S)); split=> //.
    exact: (@allard_linear_tangent_jacobian R k n m L A x S bounded Ax plane).
have pull := @set_varifold_integral R n k A J dimension local_rect borel_J a.
have restrict_A := @restricted_integral_zero_extension_iff R X HX measure_H A jac a meas_A.
have area := @allard_2_8_6_a_lipschitz R k n m A A L a rect_A meas_A meas_A (@subset_refl X A) lip_L.
split.
- move/pull=> h.
  apply: area.1; apply: restrict_A.1.
  exact: (measure_integral_almost_equal measure_A h agreement).
- move/area=> h.
  apply: pull.2.
  exact: (measure_integral_almost_equal measure_A (restrict_A.2 h) (measure_almost_equal_sym agreement)).
Qed.

End LinearCarrierArea.
