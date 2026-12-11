(** Federer (1969), 4.5.9(5), pp. 491–492. Apply the 4.2.1 slice
    estimate to a normal plateau of the actual boundary cycle.
    The selected open cut has its boundary mass bounded by the
    original variation on the enclosing ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness
  RealMetricBackground CurrentSpaces CurrentDomain CurrentBoundary
  IsotropyGroupTopology SmoothCompactSet
  CurrentSupportNegate CurrentSupportGeometry CurrentIntegrationCriterion
  NormalCurrentsUP NormalisedCurrentSealed CurrentMassSealed
  CurrentVariationSubadditive CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentAmbientVariation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentRadonSupport CurrentSliceNormal CurrentSlicesUP
  CurrentSliceMonotoneIntegral BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement LipschitzUP LipschitzBasic
  LipschitzConstant
  MetricLocalLipschitzContinuity MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasurePushforward MeasureSubsetIntegral RadonMeasureUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  ScalarLebesgueBallContext LebesgueScalarMeasure TopologicalBorel
  PartialFunctionUP PartialFunctionBasic
  SubgraphCoreRelativeBallGeometry GaussGreenLocalNormalCompactPlateau
  GaussGreenGermRestriction SubgraphCoreEndpointRadiusSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointSelectedBallBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N d : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R N F).
Local Notation C d := (@current_space R h2 N F hF d).
Local Notation bd := (@current_boundary R h2 N d F hF).
Local Notation M := (@CurrentMass.value R h2 N d F hF).
Local Notation rep k := (@is_integration_representable_current R h2 N k F hF).
Local Notation mu k T hT := (@NormalisedCurrent.measure R h2 N k F hF T hT).
Local Notation gamma k T hT := (@current_ambient_variation R h2 N k T hT).
Local Notation spt k := (@current_support R h2 N F hF k).
Local Notation cut k T hT B hB :=
  (@current_measurable_restriction R h2 N k F hF T hT B hB).
Local Notation lift B := ([set x : UT | B (set_val x)]).

(** Source for [endpoint_lift_open_measurable]:
    An open ball lifts to a measurable subset of the original
    variation domain for the selection and restriction in
    Federer 4.5.9(5), p. 493. *)
Local Lemma endpoint_lift_open_measurable k (T : C k) (hT : rep k T)
    (O : set XT) : open O -> measure_measurable (mu k T hT) (lift O).
Proof.
move=> hO.
apply: (@current_slice_borel_set_measurable R h2 N F hF k T hT).
apply: open_borel_set.
exact: ((@continuousP UT XT set_val).1
  (@set_type_val_continuous XT F) O hO).
Qed.

(** Source for [subgraph_core_endpoint_selected_ball_boundary]: the
    radius choice of Federer 4.5.9(5), p. 491. The positive slack
    permits a radius even when the enclosing ball has zero variation. *)
Theorem subgraph_core_endpoint_selected_ball_boundary
    (T : C d.+1) (hT : rep d.+1 T) (a : X) (r e : R) :
  @is_locally_normal_current R h2 N F hF d.+1 T -> bd T = 0 ->
  0 < r -> 0 < e -> exists s : R, r < s < 2 * r /\
  exists hB : measure_measurable (mu d.+1 T hT)
      (lift [set y : XT | NX (y - a) < s]),
    (r%:E * M (bd (cut d.+1 T hT
       (lift [set y : XT | (NX (y-a) < s)%R]) hB)) <=
     gamma d.+1 T hT [set y : XT | (NX (y-a) <= 2 * r)%R] + (r * e)%:E)%E.
Proof.
move=> hLocal hCycle hr he.
pose K := @closed_ball_index R N a (2 * r).
pose B := smooth_compact_carrier K.
have [W [Q [hW hKW hQ hSame hBSame]]] :=
  @gauss_green_local_normal_compact_plateau R h2 N d K T hLocal.
pose hQT := hQ.1.1.
pose hQB := hQ.1.2.
have hWT := @endpoint_lift_open_measurable d.+1 T hT W hW.
have hWQ := @endpoint_lift_open_measurable d.+1 Q hQT W hW.
have hVar := @gauss_green_germ_variation R h2 N d.+1 W hW
  T Q hT hQT hSame hWT hWQ B hKW.
have [hMu hRadon] := @current_ambient_variation_laws R h2 N d.+1 T hT.
have hFin : (gamma d.+1 T hT B < +oo)%E :=
  radon_compact_finite hRadon (smooth_compact_is_compact K).
pose c := fine (gamma d.+1 T hT B).
have hC : 0 <= c := fine_ge0 (measure_nonnegative hMu B).
have eC : gamma d.+1 T hT B = c%:E.
  apply/esym/fineK.
  by rewrite (ge0_fin_numE (measure_nonnegative hMu B)).
pose u := @ball_distance R N a.
pose hLip := @ball_distance_lipschitz R N a.
pose hu := metric_local_lipschitz_continuous_whole
  (metric_lipschitz_is_local hLip).
pose slice s := @current_slice_plus R h2 N d F hF u hu Q hQT hQB s.
pose band := current_slice_monotone_between (fun x : UT => u (set_val x))
  r (2 * r).
have hBand : band `<=` lift B.
  move=> x /andP [_ hx]; exact: ltW hx.
have hmQ := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N d.+1 F hF Q hQT)).
have hBandMass : (mu d.+1 Q hQT band <= c%:E)%E.
  have h := @measure_mono R UT _ hmQ _ _ hBand.
  have eQ : gamma d.+1 Q hQT B = mu d.+1 Q hQT (lift B) := erefl _.
  by rewrite -eC hVar eQ.
have hCoarea := @current_slice_plus_open_interval_upper_integral
  R h2 N d F hF u hLip Q hQ r (2 * r).
have hOne := extended_scale_le_one (metric_lipschitz_constant_nonnegative hLip)
  (@ball_distance_lipschitz_constant R N a) (measure_nonnegative hmQ band).
have hInt : (measure_subset_upper_integral (@lebesgue_scalar_measure R)
    `]r,(2*r)%R[ (partial_function_total (fun s => M (slice s))) <= c%:E)%E :=
  le_trans hCoarea (le_trans hOne hBandMass).
have [E [hCount hGood]] := @current_slice_countable_exceptional_levels
  R h2 N d F hF u hu Q hQT hQB.
have hAE : measure_almost_everywhere (@lebesgue_scalar_measure R) (~` E).
  rewrite /measure_almost_everywhere setCK.
  exact: scalar_lebesgue_countable_null hCount.
have hr2 : r < 2 * r by lra.
have [s [hs [hsE hM]]] := @subgraph_core_endpoint_radius_selection R
  (fun s => M (slice s)) (~` E) r (2 * r) c e hr2 hC he hAE hInt.
have [hNullT hNullB] := hGood s hsE.
have eSlice := @current_slice_plus_eq_minus_of_null_levels R h2 N d F hF
  u hu Q hQT hQB s hNullT hNullB.
pose O := [set y : XT | NX (y-a) < s].
have hO := @subgraph_core_norm_ball_open R N a s.
have hOB : O `<=` B by move=> y hy; exact: ltW (lt_trans hy (andP hs).2).
have hOW : O `<=` W := subset_trans hOB hKW.
have hBT := @endpoint_lift_open_measurable d.+1 T hT O hO.
have hBQ := @endpoint_lift_open_measurable d.+1 Q hQT O hO.
have eCut := @gauss_green_germ_cut R h2 N d.+1 W hW T Q hT hQT hSame
  hWT hWQ O hOW hBT hBQ.
have eOpen : cut d.+1 Q hQT (lift O) hBQ =
    cut d.+1 Q hQT (@current_slice_strict_sublevel R N F u s)
    (@current_slice_strict_sublevel_measurable R h2 N F hF u hu d.+1 Q hQT s).
  by have -> : hBQ = (@current_slice_strict_sublevel_measurable
    R h2 N F hF u hu d.+1 Q hQT s) := Prop_irrelevance _ _.
pose Dcut := cut d (bd Q) hQB (@current_slice_strict_sublevel R N F u s)
  (@current_slice_strict_sublevel_measurable R h2 N F hF u hu d (bd Q) hQB s).
have hAvoid : spt d (bd Q) `<=` ~` W.
  by move: hBSame; rewrite hCycle sub0r current_support_negate.
have hmBQ := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N d F hF (bd Q) hQB)).
have hNull := @current_radon_outside_support_null R h2 N d F hF (bd Q) hQB.
have hD : M Dcut = 0%E.
  rewrite /Dcut current_measurable_restriction_mass.
  apply: (measure_null_subset hmBQ _ hNull) => x hx hspt.
  exact: (hAvoid _ hspt) (hOW _ hx).
have eBoundary : bd (cut d.+1 T hT (lift O) hBT) = slice s + Dcut.
  by rewrite eCut eOpen /slice eSlice /current_slice_minus /Dcut subrK.
have hBd := le_trans (current_mass_subadditive (slice s) Dcut)
  (leeD hM (lexx _)).
rewrite hD adde0 -eBoundary in hBd.
have hrE : (0 <= r%:E)%E by rewrite lee_fin ltW.
have hScaled := lee_wpmul2l hrE hBd.
have eLen : 2 * r - r = r by ring.
have hr0 : r != 0 by rewrite (gt_eqF hr).
rewrite eLen -EFinM mulrDr [r * (c/r)]mulrC (divfK hr0)
  EFinD -eC in hScaled.
exists s; split; first exact hs.
by exists hBT.
Qed.

(** Source for [subgraph_core_endpoint_selected_ball_boundary_open_ambient]:
    the same radius choice with the full-domain interior witness
    and the ambient variation used in Federer 4.5.9(5), p. 491. *)
Theorem subgraph_core_endpoint_selected_ball_boundary_open_ambient
    (hU : forall x, F x -> norm_domain_interior NX F x) :
  forall (T : @current_space R h2 N F hU d.+1)
    (hT : @is_integration_representable_current R h2 N d.+1 F hU T)
    (a : X) (r e : R),
  @is_locally_normal_current R h2 N F hU d.+1 T ->
  @current_boundary R h2 N d F hU T = 0 -> 0 < r -> 0 < e ->
  let g := @CurrentOpenAmbientVariation.value R h2 N d.+1 F hU T hT in
  let B := [set y : XT | NX (y-a) <= 2 * r] in
  (g B < +oo)%E /\ exists s : R, r < s < 2 * r /\
  let O := lift [set y : XT | NX (y-a) < s] in
  exists hB : measure_measurable (@NormalisedCurrent.measure R h2 N d.+1
      F hU T hT) O,
    (r%:E * @CurrentMass.value R h2 N d F hU
      (@current_boundary R h2 N d F hU
        (@current_measurable_restriction R h2 N d.+1 F hU T hT O hB)) <=
     g B + (r * e)%:E)%E.
Proof.
have -> : hU = hF := Prop_irrelevance _ _.
move=> T hT a r e hTloc hCycle hr he.
have eGamma : @CurrentOpenAmbientVariation.value R h2 N d.+1 F hF T hT
    = gamma d.+1 T hT := @current_open_ambient_variation_actual
      R h2 N d.+1 F hF T hT.
cbn zeta.
rewrite eGamma; split.
- have hR := (@current_ambient_variation_laws R h2 N d.+1 T hT).2.
  pose K := @closed_ball_index R N a (2 * r).
  have hFin := radon_compact_finite hR (smooth_compact_is_compact K).
  exact hFin.
exact: subgraph_core_endpoint_selected_ball_boundary hTloc hCycle hr he.
Qed.
End SubgraphCoreEndpointSelectedBallBoundary.
