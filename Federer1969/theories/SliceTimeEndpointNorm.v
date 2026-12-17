(** Federer (1969), 4.3.9 (3), p. 445: the flat norm
    of the difference of the endpoint slices is measurable.
    Use the countable test family of 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm RealMetricBackground
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  CurrentSpaces CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormBasic CurrentPointEvaluation FlatCurrentSpaces FlatCurrentsUP FlatCurrentClosure
  LinearSubspaceRepresentationUP ModuleQuotient SmoothCompactSet LipschitzUP
  LipschitzConstant LipschitzConstantSealed OpenLocalLipschitzCompact
  MapSliceDefinition MapSliceTestDense SlicePropertiesFlat SlicePropertiesFlatSeparable
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureCountableClosure MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableFunctionBorel
  MeasurableAlmostModification MeasurableExtendedRationalRays MeasurableTotalBasic
  MeasurableRealEmbedding TopologicalBorel BorelFunctionBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages ExtendedRealOrderTopology
  SummableRealNormed TotalScalarMeasurability ScalarRemainderMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeEndpointNorm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DT := (@current_test_space R h2 N U hU k).
Local Notation act := (@current_value R h2 N U hU k).
Local Notation Flat := (@is_flat_current_supported_in R h2 N k U hU K).
Local Notation FK := (@current_flat_norm R h2 N k U hU K).
Local Notation normF := (@current_flat_test_seminorm R h2 N k U hU K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable T : C (k+n).
Hypothesis hTK : @is_flat_current_supported_in R h2 N (k+n) U hU K T.
Hypothesis hTF : @is_flat_current R h2 N (k+n) U hU T.
Variables f g : X -> Y.
Hypotheses (hF : @is_locally_metric_lipschitz R XT YT U f)
  (hG : @is_locally_metric_lipschitz R XT YT U g).
Local Notation Slice u hu y := (@map_slice R h2 N n k U hU u hu T hTF y).
Local Notation D y := (Slice g hG y - Slice f hF y).
Local Notation F y := (FK (D y)).

(** Source for [slice_time_endpoint_difference_flat_ae]:
    apply the compact flat assertion of Federer 4.3.2 (4),
    p. 438, to each endpoint of 4.3.9 (3), p. 445. *)
Lemma slice_time_endpoint_difference_flat_ae :
  measure_almost_everywhere Leb [set y : YT | Flat (D y)].
Proof.
have hLf := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U f
  (smooth_compact_carrier K) hU hF (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hLg := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U g
  (smooth_compact_carrier K) hU hG (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hf := @federer_4_3_2_4 R h2 N n U hU f hF K _ (LipschitzConstant.laws hLf)
  k T hTK hTF.
have hg := @federer_4_3_2_4 R h2 N n U hU g hG K _ (LipschitzConstant.laws hLg)
  k T hTK hTF.
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hf hg)).
move=> y [[_ hfK] [_ hgK]].
exact: (@subspace_sub R (C k) (@flat_current_subspace R h2 N k U hU K)
  _ _ hgK hfK).
Qed.

(** Source for [slice_time_endpoint_flat_norm_measurable]:
    the extended flat norm in Federer 4.3.9 (3), p. 445,
    is the supremum of the countable measurable bounded
    test values. The test family comes from 4.3.1, p. 437,
    and the measurable test actions from 4.3.2 (1), pp. 437–438. *)
Lemma slice_time_endpoint_flat_norm_measurable :
  @is_measure_measurable_function R YT (extended_real_line R) Leb
    (partial_function_total (fun y : YT => F y)).
Proof.
have hA := slice_time_endpoint_difference_flat_ae.
have [D0 [hDc hDdense]] := @map_slice_test_flat_dense R h2 N k U hU K.
pose D1 := [set psi : DT | D0 psi /\ normF psi <= 1].
have hD1c : countable D1 := sub_countable (subset_card_le (fun psi (hp : D1 psi) => hp.1)) hDc.
have hMeas psi : @is_measure_measurable_function R YT (real_line_metric R) Leb
    (partial_function_total (fun y : YT => (act (D y) psi : real_line_metric R))).
  have hf := @slice_value_measurable R h2 N n k U hU f hF T hTF psi.
  have hg := @slice_value_measurable R h2 N n k U hU g hG T hTF psi.
  have hf' := total_scalar_real_measurable hLeb (real_integrand_measurable_scalar_norm hLeb hf).
  have hg' := total_scalar_real_measurable hLeb (real_integrand_measurable_scalar_norm hLeb hg).
  have hD := measurable_total_real_subtract hLeb hg' hf'.
  have heq : (fun y : YT => (act (D y) psi : real_line_metric R)) =
      (fun y : YT => (act (Slice g hG y) psi - act (Slice f hF y) psi : real_line_metric R)).
    by apply: funext=> y; rewrite -!current_point_evaluation_values linearB.
  by rewrite heq.
have hDomain : measure_almost_everywhere Leb
    (partial_function_domain (partial_function_total (fun y : YT => F y))).
  rewrite partial_function_total_domain.
  exact: (measure_almost_everywhere_true hLeb).
apply: ((@measurable_extended_rational_upper_rays_iff R YT Leb hLeb _ hDomain).2).
move=> a.
pose c := (ratr a : R).
pose Bands := \bigcap_(psi in D1) [set y : YT | `|act (D y) psi| <= c].
have hBands : measure_measurable Leb Bands.
  apply: (measure_measurable_countable_intersection hLeb hD1c)=> psi _.
  have hAbs := measurable_total_real_absolute hLeb (hMeas psi).
  have hRay : borel_set [set t : real_line_metric R | t <= c].
    apply: closed_borel_set; exact: closed_le.
  have hPre := measurable_function_borel_preimage hLeb hAbs hRay.
  by rewrite partial_function_total_preimage in hPre.
have hBandMatch y : Flat (D y) -> (Bands y <-> (F y <= c%:E)%E).
  move=> hy.
  have [w hw] := subspace_representation_full (@flat_current_space_laws R h2 N k U hU K) hy.
  have hFin := @flat_current_norm_value R h2 N k U hU K w.
  rewrite hw in hFin.
  split.
  - move=> hBand.
    apply: (@slice_flat_dense_bound R h2 N k U hU K D0 (D y) _ c hDdense hFin).
    move=> psi hDpsi hPsi.
    exact: hBand psi (conj hDpsi hPsi).
  move=> hUpper.
  have hc : @flat_current_norm R h2 N k U hU K w <= c.
    by move: hUpper; rewrite hFin lee_fin.
  move=> psi [hDpsi hPsi].
  have hTest := @current_flat_dual_finite_bound R h2 N k U hU K (act (D y)) _ hFin psi.
  apply: le_trans hTest _.
  have hz : 0 <= @flat_current_norm R h2 N k U hU K w.
    exact: real_seminorm_nonnegative (@flat_current_norm_is_norm R h2 N k U hU K).1 w.
  have hProd := ler_wpM2l hz hPsi.
  rewrite mulr1 in hProd.
  exact: le_trans hProd hc.
refine (@measurable_set_null_modification R YT Leb hLeb (~` Bands)
  (partial_function_preimage (partial_function_total (fun y : YT => F y))
    [set a' : extended_real_line R | (c%:E < a')%E])
  (~` [set y : YT | Flat (D y)]) hA _ _).
- move=> y hy.
  have hFlat : Flat (D y) by apply: contrapT=> hn; exact: hy hn.
  have hMatch := hBandMatch y hFlat.
  rewrite partial_function_total_preimage.
  change ((~ Bands y) <-> (c%:E < F y)%E).
  rewrite ltNge.
  split.
  - move=> hNot; apply/negP=> hLe.
    exact: hNot (hMatch.2 hLe).
  move/negP=> hNot hIn.
  exact: hNot (hMatch.1 hIn).
exact: (@measure_measurable_complement R YT Leb Bands hBands).
Qed.
End SliceTimeEndpointNorm.
