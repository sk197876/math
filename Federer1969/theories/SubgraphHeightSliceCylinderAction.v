(** Federer (1969), 4.5.9 (13), p. 489. A compact cylinder test on
    a height fibre pulls back to the base test times the cutoff's
    value at that height. With (12), (7) and the signed local slice
    integral, this yields the projected signed test endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentPointEvaluation CurrentDegreeTransport
  CurrentContraction CurrentIntegrationCriterion CurrentBoundary
  FlatCurrentsUP FlatCurrentUnion MapSliceLocalFlat EuclideanLebesgueDimensions
  MeasureAlmostUP MeasureAlmostBasic MeasureUP MeasureBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic PartialFunctionBasic
  ExtendedRealOrderTopology SlicePropertiesIntegral
  TotalNonnegativeExtendedScaleIntegral CurrentOpenAmbientVariationSealed
  RadonMeasureUP NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopCoefficient NormalTopCutoff NormalTopCutoffLifts
  NormalTopBoundaryValue SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphHeightSliceMap SubgraphHeightEmbedPushforward
  SubgraphHeightEmbedCylinderTest SubgraphHeightSliceAmbientIntegral
  SubgraphHeightSliceProjectedIntegral SubgraphLevelTestVariationBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSliceCylinderAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV d).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation CX k := (@current_space R h2 N setT hU k).
Local Notation cvX := (@current_value R h2 N setT hU d).
Local Notation cvZ := (@current_value R h2 n setT hV d).
Local Notation D := (@current_test_space R h2 n setT hV d).
Local Notation beta j s := (@normal_top_cutoff R j.+1 s).
Local Notation theta := (@normal_top_theta R h2 d).
Local Notation push s := (@subgraph_height_embed_pushforward R h2 n d s).
Local Notation h := (@subgraph_height_map R n).
Local Notation hLocal := (@subgraph_height_map_local_lipschitz R n).
Local Notation lflat := (@is_locally_flat_current R h2 N (d + 1) setT hU).
Local Notation local_slice T hT y :=
  (@map_slice_local R h2 N 1 d setT hU h hLocal T hT y).
Local Notation last := (@normal_top_last_form R h2 n).
Local Notation transport := (@current_degree_transport R h2 N setT hU
  (d + 1) (1 + d) (addnC d 1)).
Local Notation contr T :=
  (@current_contraction R h2 N 1 d setT hU last (transport T)).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).

(** Source for [subgraph_height_cylinder_signed_integral]: the
    finite signed integrals with compact ambient tests in Federer
    4.5.9 (13), p. 489, use the actual fibre image from (12) and
    the local version of 4.3.2(1), p. 438. *)
Theorem subgraph_height_cylinder_signed_integral
    (S : CX (d + 1)) (hS : lflat S) (B : Y -> C) (psi : D) j :
  measure_almost_everywhere Leb [set y : Y |
    local_slice S hS y = - push (y ord0) (B y)] ->
  is_measure_integral Leb (real_total_integrand
    (fun y : Y => beta j (y ord0) * (- cvZ (B y) psi)))
    (cvX (contr S) (theta psi j))%:E.
Proof.
move=> hAE.
have hI := @subgraph_height_ambient_test_integral R h2 n d S hS (theta psi j).
apply: (slice_real_total_almost_integral hLeb _ hI).
apply: (measure_almost_everywhere_mono hLeb _ hAE) => y hy /=.
by rewrite hy current_value_negate subgraph_height_embed_cylinder_test_action
  mulrN.
Qed.

Local Notation Q f := (@normal_top_last_current R h2 d
  (@subgraph_current_boundary R h2 n f)).
Local Notation var Q := (@normal_top_variation R h2 n d Q).
Local Notation rep :=
  (@is_integration_representable_current R h2 N d setT hU).
Local Notation bd := (@current_boundary R h2 n d setT hV).

(** Source for [subgraph_height_signed_first_endpoint]: the signed
    part of Federer 4.5.9 (13), p. 489, given the unprojected fibre
    boundary identity of (12) and summability of the level actions
    supplied by the mass bound of (13). *)
Theorem subgraph_height_signed_first_endpoint
    (f : Z -> R) (T : CB) (S : CX (d + 1)) (hS : lflat S)
    (B : Y -> C) (psi : D) :
  @subgraph_current_hypotheses R h2 n T f ->
  contr S = Q f -> rep (Q f) ->
  @is_radon_measure R ZT (normal_top_image (var (Q f))) ->
  measure_almost_everywhere Leb [set y : Y |
    local_slice S hS y = - push (y ord0) (B y)] ->
  is_measure_summable Leb (real_total_integrand (fun y => cvZ (B y) psi)) ->
  is_measure_integral Leb (real_total_integrand
    (fun y => cvZ (B y) psi)) (cvZ (bd T) psi)%:E.
Proof.
move=> hHyp hContr hQ hR hAE hA.
apply: (@subgraph_height_projected_signed_integral R h2 d f T psi
  (fun y => cvZ (B y) psi) hHyp hQ hR hA) => j.
rewrite -hContr.
exact: (@subgraph_height_cylinder_signed_integral S hS B psi j hAE).
Qed.
(** Source for [subgraph_height_signed_first_endpoint_dominated]:
    the signed part of Federer 4.5.9 (13), p. 489, with the variation
    formula supplying an integrable majorant for the boundary test. *)
Theorem subgraph_height_signed_first_endpoint_dominated
    (f : Z -> R) (T : CB) (S : CX (d + 1)) (hS : lflat S)
    (B : Y -> C) (psi : D) (H : Y -> extended_real_line R) :
  @subgraph_current_hypotheses R h2 n T f ->
  contr S = Q f -> rep (Q f) ->
  @is_radon_measure R ZT (normal_top_image (var (Q f))) ->
  measure_almost_everywhere Leb [set y : Y |
    local_slice S hS y = - push (y ord0) (B y)] ->
  is_measure_summable Leb (partial_function_total H) ->
  measure_almost_everywhere Leb [set y : Y |
    ((`|cvZ (B y) psi|)%:E <= H y)%E] ->
  is_measure_integral Leb (real_total_integrand
    (fun y => cvZ (B y) psi)) (cvZ (bd T) psi)%:E.
Proof.
move=> hHyp hContr hQ hR hAE hH hBound.
pose a y := cvZ (B y) psi.
have hMinus : measure_almost_everywhere Leb
    [set y | ((`|- a y|)%:E <= H y)%E].
  apply: (measure_almost_everywhere_mono hLeb _ hBound) => y hy.
  by rewrite /= normrN.
have [b hB] := @subgraph_height_cutoff_action_summable R
  (fun y => - a y) H
  (fun j => (@subgraph_height_cylinder_signed_integral S hS
    B psi j hAE).1) hH hMinus.
have hB' := @real_total_integral_scale R Y Leb hLeb
  (fun y => - a y) b (-1 : R) hB.
have e : (fun y => (-1 : R) * - a y) = a.
  by apply: funext => y; rewrite mulN1r opprK.
rewrite e mulN1r in hB'.
apply: (@subgraph_height_signed_first_endpoint f T S hS B psi
  hHyp hContr hQ hR hAE).
exists (- b); exact: hB'.
Qed.
(** Source for [subgraph_height_signed_first_endpoint_compact_mass]:
    the compact-set variation version of the argument for the first
    equality of Federer 4.5.9 (13), p. 489. A compact base set covering
    the support of the test supplies an integrable majorant. *)
Theorem subgraph_height_signed_first_endpoint_compact_mass
    (f : Z -> R) (T : CB) (S : CX (d + 1)) (hS : lflat S)
    (B : Y -> C) (sigma : Y -> set ZT -> \bar R) (psi : D) :
  @subgraph_current_hypotheses R h2 n T f ->
  contr S = Q f -> rep (Q f) ->
  @is_radon_measure R ZT (normal_top_image (var (Q f))) ->
  measure_almost_everywhere Leb [set y : Y |
    local_slice S hS y = - push (y ord0) (B y)] ->
  (forall y, is_measure (sigma y)) ->
  measure_almost_everywhere Leb [set y : Y |
    exists hy : @is_integration_representable_current R h2 n d setT hV (B y),
    sigma y = @CurrentOpenAmbientVariation.value R h2 n d setT hV (B y) hy] ->
  (forall K : set ZT, compact K -> is_measure_summable Leb
    (partial_function_total (fun y : Y => sigma y K))) ->
  is_measure_integral Leb (real_total_integrand
    (fun y => cvZ (B y) psi)) (cvZ (bd T) psi)%:E.
Proof.
move=> hHyp hContr hQ hR hAE hm hActual hSummable.
have [K [M [hK [hM hB]]]] := @subgraph_level_test_compact_variation_bound
  R h2 n d psi.
pose H y := (M%:E * sigma y K)%E.
apply: (@subgraph_height_signed_first_endpoint_dominated f T S hS
  B psi H hHyp hContr hQ hR hAE).
- have [b hb] := hSummable K hK.
  have hME : (0 <= M%:E)%E by rewrite lee_fin.
  have hScale := @total_nonnegative_extended_scale_integral R Y Leb hLeb
    (fun y => sigma y K) b%:E M%:E
    (fun y => measure_nonnegative (hm y) K) hb hME.
  rewrite -EFinM in hScale.
  exists (M * b); exact: hScale.
- apply: (measure_almost_everywhere_mono hLeb _ hActual) => y [hy hSigma].
  rewrite /= /H hSigma.
  exact: (hB (B y) hy).
Qed.
End SubgraphHeightSliceCylinderAction.
