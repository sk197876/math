(** Federer (1969), 4.5.9 (13), p. 489. The signed test identity
    follows from the actual level boundary fibres in (12), (7), and
    the compact-set variation bound of (13). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateBoundary CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws RadonMeasureUP MetricSubsetBackground
  TopologicalBorel LebesgueScalarMeasure SlicePropertiesFlatSummable
  MeasureIntegralUP PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP
  NormalTopSlabForm NormalTopCoefficient NormalTopStatement
  NormalTopBoundaryValue SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphSmoothingBoundaryContractions SubgraphSmoothingBoundaryVariation
  SubgraphNormalTopInputs
  SubgraphHeightLevelPushforward SubgraphHeightSliceCurrent
  SubgraphHeightBoundarySlice SubgraphLevelVariationBorel
  SubgraphHeightSliceCylinderAction SubgraphHeightIntegralCoordinate
  SubgraphHeightSliceEndpoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSignedEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation ZT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation D := (@current_test_space R h2 n setT hV d).
Local Notation cv := (@current_value R h2 n setT hV d).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep :=
  (@is_integration_representable_current R h2 n d setT hV).
Local Notation S f := (@subgraph_boundary_height_current R h2 d f).
Local Notation SF f T hHyp := (@subgraph_boundary_height_flat R h2 d
  f T hHyp).
Local Notation B f hf y := (bd (@subgraph_height_level_current R h2 n
  f hf (y ord0))).
Local Notation sigma := (@subgraph_level_variation R h2 d).
Local Notation measf hHyp := (let: And3 hF _ _ := hHyp in hF).

(** Source for [subgraph_height_signed_13_from_variation]: the first
    equality of Federer 4.5.9 (13), p. 489, integrates the actual
    signed boundary test actions of the closed superlevels in (12).
    The compact-set case of the variation identity supplies the
    finite majorants. *)
Theorem subgraph_height_signed_13_from_variation (f : Z -> R) (T : C)
    (hHyp : @subgraph_current_hypotheses R h2 n T f) (psi : D) :
  let bs := fun y : Y => B f (measf hHyp) y in
  measure_almost_everywhere Leb [set y | rep (bs y)] ->
  (forall K : set ZT, compact K -> is_measure_summable Leb
    (partial_function_total (fun y : Y => sigma (bs y) K))) ->
  is_measure_integral Leb (real_total_integrand
    (fun y => cv (bs y) psi)) (cv (bd T) psi)%:E.
Proof.
move=> bs hRepAE hCompact.
have [_ [hQ _]] := @subgraph_smoothing_vertical_projected_bound R h2 d
  f T hHyp.
have [_ [_ hR _]] := @subgraph_normal_top_inputs R h2 d f T hHyp.
apply: (@subgraph_height_signed_first_endpoint_compact_mass R h2 d f T
  (S f) (SF f T hHyp) bs (fun y => sigma (bs y)) psi hHyp
  _ hQ hR).
- by rewrite subgraph_boundary_height_current_roundtrip.
- exact: (@subgraph_boundary_height_slice_level_almost R h2 d f T hHyp).
- move=> y; rewrite /subgraph_level_variation; case: pselect => [hy | _].
    exact: current_open_ambient_variation_measure.
  exact: measure_approximate_zero_measure_law.
- apply: (measure_almost_everywhere_mono hLeb _ hRepAE) => y hy.
  exists hy; exact: subgraph_level_variation_represented.
- exact: hCompact.
Qed.
(** Source for [subgraph_height_signed_13_from_representability]:
    the first equality of Federer 4.5.9 (13), p. 489, follows from
    the strong (12) and the compact Borel form of the second equality.
    Only the a.e. representability of the base level boundaries is
    still an input. *)
Theorem subgraph_height_signed_13_from_representability
    (f : Z -> R) (T : C) (hHyp : @subgraph_current_hypotheses R h2 n T f)
    (psi : D) :
  measure_almost_everywhere Leb [set y : Y | rep (B f (measf hHyp) y)] ->
  is_measure_integral Leb (real_total_integrand
    (fun y : Y => cv (B f (measf hHyp) y) psi)) (cv (bd T) psi)%:E.
Proof.
move=> hRepAE.
pose bs (y : Y) := B f (measf hHyp) y.
have hStrong := @subgraph_boundary_height_slice_level_almost R h2 d f T hHyp.
have hQ := measure_almost_everywhere_and hLeb hRepAE hStrong.
have [_ _ hNormal] := hHyp.
have hB := hNormal.2.
pose nu := @CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB.
have hMeasure := @current_open_ambient_variation_measure R h2 n d
  setT hV (bd T) hB.
have hRadon := @subgraph_base_variation_radon R h2 n d (bd T) hB.
apply: (@subgraph_height_signed_13_from_variation f T hHyp psi
  hRepAE) => K hK.
have hKB := closed_borel_set (compact_closed (radon_hausdorff hRadon) hK).
have hI := @subgraph_projected_slice_variation R h2 d f T hHyp bs hB K
  hKB hQ.
have hFin : nu K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hMeasure K)).
  exact: (radon_compact_finite hRadon hK).
exists (fine (nu K)); by rewrite fineK.
Qed.
(** Source for [federer_4_5_9_13_signed]: the first equality of
    Federer 4.5.9 (13), p. 489, for every compact smooth base test,
    with the actual scalar Lebesgue integral of the level actions. *)
Theorem federer_4_5_9_13_signed (f : Z -> R) (T : C)
    (hHyp : @subgraph_current_hypotheses R h2 n T f) (psi : D) :
  is_measure_integral (@lebesgue_scalar_measure R) (real_total_integrand
    (fun s => cv (bd (@subgraph_height_level_current R h2 n f
      (measf hHyp) s)) psi)) (cv (bd T) psi)%:E.
Proof.
have hRep := @subgraph_height_level_boundary_representable R h2 d f T hHyp.
have hI := @subgraph_height_signed_13_from_representability
  f T hHyp psi hRep.
rewrite slice_real_total_integrandE.
rewrite slice_real_total_integrandE in hI.
exact: (@subgraph_height_integral_coordinate R _ _ hI).
Qed.
End SubgraphHeightSignedEndpoint.
