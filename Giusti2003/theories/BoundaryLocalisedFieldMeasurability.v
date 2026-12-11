(** Giusti (2003), section 8.5, p. 284, and (10.8).
    The measurable field and its gradient remain measurable
    after a smooth cutoff, with the original product formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormClassOneDirectionalField NormClassZeroTopology
  Hom HomCompositionDeterminant NormHigherCurveDerivativeUP FiniteNormMetricPolish
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext MeasureUP MeasureRestriction
  MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic MeasurableIdentityCriterion
  BorelFunctionBasic TopologicalBorel BorelRegularMeasureUP TotalScalarLpUP RealMetricBackground ScalarNormExtendedEmbedding.
From Giusti2003 Require Import BoundaryMeasurableScalarProduct BoundaryMeasurableRankOne.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLocalisedFieldMeasurability.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation ST := (real_norm_metric_space GS).
Local Notation RT := (real_line_metric R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable P : set E.
Local Notation mu := (measure_restrict Leb P).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation M T f := (@is_measure_measurable_function R E [the topologicalType of T]
  mu (partial_function_total (f : E -> T))).
Variable eta : X -> R^o.
Variable J : X -> Hom X R^o.
Hypothesis hEta : is_norm_class_one_field NX NS setT eta J.
Variables (v : X -> Y) (F : X -> H).
Local Notation Z := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).
Local Notation e := (@coordinate_basis R m).

Theorem giusti_10_3_localised_field_components :
  M YT v -> M HT F ->
  M YT (fun x => eta x*:v x) /\ M HT (fun x => eta x*:F x) /\ M HT (Z).
Proof.
move=> hv hF.
have hId := (@measurable_identity_iff_open_sets R E mu hm).2
  (fun W hW => measure_restrict_measurable P (@borel_regular_open_measurable R E _ (@euclidean_lebesgue_borel_regular R m) W hW)).
have hScalar (f : X -> R^o) : norm_class_zero NX NS setT f -> M ST f.
  move=> hf.
  have hL : continuous (fun x : XT => (f x : ST)).
    move=> x; exact: (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT f x hf Logic.I).
  have hB := borel_function_composition
    (continuous_borel_function (@euclidean_distribution_inner_to_norm R m)) (continuous_borel_function hL).
  exact: (@measurable_total_borel_postcomposition R E E ST mu hm (fun x => x) f hId hB).
have hChi := hScalar eta (norm_class_one_zero hEta).
have hJM i : M RT (fun x => J x (e i)).
  have hJ0 := @norm_class_one_directional_continuous R X R^o NX NS GX GS setT eta J (e i) hEta.
  exact: (@measurable_total_borel_postcomposition R E ST RT mu hm _ _ (hScalar _ hJ0)
    (continuous_borel_function (@scalar_norm_real_identity_continuous R))).
have hSepV := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hBasisH := @hom_rank_one_baseP R X Y m k
  e (@coordinate_basisP R m) (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH GH _ _ hBasisH.
have hF0 := @giusti_10_1_measurable_scalar_product R E H (@euclidean_hom_inner_product R m k) hH
  mu hm hSepH eta F hChi hF.
have hZ := @giusti_10_1_measurable_cutoff_rank_one R E m k mu hm v J hv hJM.
split.
- exact: (@giusti_10_1_measurable_scalar_product R E Y (@euclidean_inner_product R k) hY
    mu hm hSepV eta v hChi hv).
exact: (conj hF0 hZ).
Qed.
Theorem giusti_10_3_localised_field_measurable :
  M YT v -> M HT F ->
  M YT (fun x => eta x*:v x) /\ M HT (fun x => eta x*:F x+Z x).
Proof.
move=> hv hF.
have [hV [hP hZ]] := giusti_10_3_localised_field_components hv hF.
have hBasisH := @hom_rank_one_baseP R X Y m k
  e (@coordinate_basisP R m) (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH GH _ _ hBasisH.
split=> //.
exact: (@giusti_10_1_measurable_field_sum R E H (@euclidean_hom_inner_product R m k) hH mu hm
  hSepH _ _ hP hZ).
Qed.
End BoundaryLocalisedFieldMeasurability.
