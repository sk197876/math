(** Federer (1969), 4.5.9(5), p. 492. Project the actual open-ball
    restriction of S. Its horizontal action has coefficient one by
    (6) and (9), and the jump cylinder is null for that projection. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric InnerOwnNormTopology HilbertFormCompactness AlternatingPairing
  CurrentSpaces CurrentEvaluation CurrentDomain CurrentSupportGeometry
    CurrentBoundary
  CurrentConstantFields CurrentDegreeTransport CurrentContraction
  CurrentIntegrationCriterion CurrentProperSupport CurrentMeasurableRestriction
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentZeroCovectorMaps
  CurrentPushforwardSealed CurrentMassSealed SmoothCompactSet
  MultivectorDualSealed OpenEuclideanCharacteristicCurrent
  EuclideanCharacteristicCurrent CurrentOpenRestrictionIdentity
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureDensityNullSets MeasureIntegralUP MeasureIntegralUniqueness
  RestrictedIntegralIdentity SummableRealFunctionUP TopologicalBorel
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  NormalTopStatement NormalTopFunctional NormalTopIntegrable
  SubgraphCurrentHead SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphCurrentDetermined
  SubgraphCutoffScalarProjection SubgraphLowerVariationEqualities
  SubgraphHeightEmbedPushforward SubgraphCoreApproximateOrder
  SubgraphCoreEndpointProjectionSet SubgraphCoreEndpointProjectedMeasure
  SubgraphCoreHorizontalSign SubgraphCoreHorizontalCutAction
  SubgraphCoreOpenCutGeometry SubgraphCoreOpenCutContraction
  SubgraphCoreCompactProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointProjectedCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R N))).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R N setT).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation rep m := (@is_integration_representable_current R h2 N m setT
  hU).
Local Notation mu m T hT := (@NormalisedCurrent.measure R h2 N m setT hU T hT).
Local Notation gamma m T hT :=
  (@CurrentOpenAmbientVariation.value R h2 N m setT hU T hT).
Local Notation cut m T hT B hB :=
  (@current_measurable_restriction R h2 N m setT hU T hT B hB).
Local Notation tr := (@current_degree_transport R h2 N setT hU n (n + 0)%N
  (esym (addn0 n))).
Local Notation const := (@current_constant_form R h2 N setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation c := (@current_contraction R h2 N n 0 setT hU const).
Local Notation p := (@normal_top_projection R n).
Local Notation pU := (fun x : UT => p (set_val x)).
Local Notation pImage := (@subgraph_height_projection_image R n).
Local Notation pSmooth := (@subgraph_height_projection_smooth R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation char P hP :=
  (@open_euclidean_characteristic_current R h2 n setT hV P hP).

Variables (T : CB) (f : Z -> R).
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation Q := (c (tr S)).
Local Notation E := (subgraph_current_jump f).
Local Notation Core := (subgraph_current_core f).
Local Notation D := (subgraph_core_endpoint_set f).
Hypothesis hS : rep n S.
Hypothesis hCarried : gamma n S hS (~` Core) = 0%E.
Variable W : set XT.
Hypothesis hW : open W.
Local Notation B := [set x : UT | W (set_val x)].
Hypothesis hB : measure_measurable (mu n S hS) B.
Variable K : smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R N)) setT.
Hypothesis hWK : W `<=` smooth_compact_carrier K.
Local Notation Rw := (cut n S hS B hB).
Variable Nbad : set Z.
Hypothesis hNBorel : @borel_set Z Nbad.
Hypothesis hNE : Nbad `<=` E.
Local Notation P := ((p @` (D `&` W)) `\` Nbad).

(** Source for [subgraph_core_endpoint_projected_current]: the
    literal p#(S restricted W) = E^n restricted P in Federer
    4.5.9(5), p. 492. Removing the jump cylinder is done on the
    original horizontal variation, and the original compact
    replacement law gives equality of the projected currents. *)
Theorem subgraph_core_endpoint_projected_current :
  exists hP : measure_measurable Leb P,
  exists hp : @is_current_proper_on_support R h2 N n n setT hU setT Rw
      p pImage,
    @CurrentPushforward.value R h2 N n n setT setT hU hV Rw
      p pImage pSmooth hp = char P hP.
Proof.
have hP : measure_measurable Leb P.
  apply: euclidean_borel_measurable.
  apply: borel_set_difference _ hNBorel.
  apply: (@subgraph_core_endpoint_projection_borel R n f W).
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R N) W).2
    (open_borel_set hW).
have hSupport := @subgraph_core_open_cut_support R h2 N setT hU n S hS W
  hB K hWK.
have hCompact := @current_support_compact_bound R h2 N n setT hU K Rw
  hSupport.
have hp := @subgraph_core_compact_projection_proper R h2 n n Rw hCompact.
have [i [V [hVOpen [hKV hPlateau]]]] :=
  @subgraph_core_compact_height_plateau R n K.
have hBound := subset_trans hSupport hKV.
have [hQ eQ] := @federer_4_5_9_9 R h2 n f T hHyp.
have hTr : rep (n + 0)%N (tr S) :=
  @subgraph_core_cut_transport_representable R h2 N setT hU n (n + 0)%N
    (esym (addn0 n)) S hS.
have hTrB := @subgraph_core_open_cut_measurable R h2 N setT hU (n + 0)%N
  (tr S) hTr W hW.
have hQB := @subgraph_core_open_cut_measurable R h2 N setT hU 0 Q hQ W hW.
have eCut := @subgraph_core_cut_transport R h2 N setT hU n (n + 0)%N
  (esym (addn0 n)) S hS hTr B hB hTrB.
have eCon := @subgraph_core_smooth_contraction_open_cut R h2 N n 0 setT hU
  const W hW (tr S) hTr hTrB hQ hQB.
rewrite -eCut in eCon.
have hBaseQ := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N 0 setT hU Q hQ).
have hmQ := distribution_representation_measure hBaseQ.
have eImage : measure_pushforward pU (mu 0 Q hQ) = Leb.
  by rewrite current_open_ambient_variation_actual in eQ.
have hE : mu 0 Q hQ (pU @^-1` E) = 0%E.
  have e := congr1 (fun t => t E) eImage.
  change (mu 0 Q hQ (pU @^-1` E) = Leb E) in e.
  rewrite e; apply: (@subgraph_core_jump_lebesgue_null R n f).
  by have [hf _ _] := hHyp.
pose A := [set x : UT | Core (set_val x)].
have hCore : mu 0 Q hQ (~` A) = 0%E.
  have [hQ' hDen] := @subgraph_core_smooth_contraction_variation R h2 N n 0
    setT hU const (tr S) hTr.
  rewrite (Prop_irrelevance hQ' hQ) in hDen.
  have hm := distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 N (n + 0)%N setT hU (tr S) hTr)).
  apply: (@measure_density_null_set R UT _ _ hm _ (~` A) hDen).
  rewrite (@subgraph_core_cut_transport_variation R h2 N setT hU
    n (n + 0)%N (esym (addn0 n)) S hS hTr).
  move: hCarried; rewrite current_open_ambient_variation_actual
    /measure_pushforward preimage_setC.
  by [].
have eSets := @subgraph_core_endpoint_off_jump_projection R n f W Nbad hNE.
have eSetsU : ((A `&` B) `\` (pU @^-1` E)) =
    ((A `&` (pU @^-1` P)) `\` (pU @^-1` E)).
  exact: (congr1 (fun H => (@set_val XT setT) @^-1` H) eSets).
have eProjected := @subgraph_core_endpoint_projected_measure R UT Z
  (mu 0 Q hQ) pU A B E P hmQ hCore hE eSetsU.
rewrite eImage in eProjected.
have hPos := @subgraph_core_horizontal_positive_density R h2 d T f hHyp.
rewrite (normal_top_variation_represented hQ)
  (normal_top_density_represented hQ) in hPos.
exists hP, hp; apply: (@current_values_extensional R h2 n n setT hV) => phi.
rewrite (@subgraph_core_compact_projection_top_test R h2 n Rw hp phi i V
  hVOpen hBound hPlateau).
have hAction := @subgraph_core_horizontal_cut_projected_integral R h2 n Q hQ
  hPos B hQB phi i (fun x hx => hPlateau (set_val x) (@hKV _ (@hWK _ hx))).
rewrite eProjected -eCon in hAction.
rewrite (@subgraph_projection_scalar_top_test_actions R h2 n phi Rw i).1
  in hAction.
have hInt := (@restricted_integral_zero_extension_iff R Z Leb
  (euclidean_lebesgue_is_measure R n) P _ _ hP).1 hAction.
have hChar := @open_euclidean_characteristic_current_action R h2 n setT hV
  P hP phi.
have eCoef : (fun x : Z => pairing (@normal_top_unit_vector R n)
    (@current_test_value R h2 n setT hV n phi x)) =
    @normal_top_coefficient R h2 n phi.
  apply: funext => x; symmetry; exact: subgraph_current_coefficient_pairing.
rewrite eCoef in hChar.
exact: EFin_inj (measure_integral_unique hInt hChar).
Qed.

(** Source for [subgraph_core_endpoint_projected_perimeter]: the
    perimeter inequality in Federer 4.5.9(5), p. 492. The boundary
    on the base is that of the literal Euclidean characteristic
    current used in 4.5.4. *)
Theorem subgraph_core_endpoint_projected_perimeter :
  exists hP : measure_measurable Leb P,
    let hFull := fun (x : Z) (_ : True) =>
      @norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x in
    (@CurrentMass.value R h2 n d setT hFull
      (@current_boundary R h2 n d setT hFull
        (@euclidean_characteristic_current R h2 n P hP)) <=
     @CurrentMass.value R h2 N d setT hU
      (@current_boundary R h2 N d setT hU Rw))%E.
Proof.
have [hP [hp eCurrent]] := subgraph_core_endpoint_projected_current.
exists hP.
have hMass := @subgraph_core_projection_boundary_mass_nonexpansive R h2 n d
  Rw hp.
rewrite eCurrent in hMass.
pose hFull := fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x.
have eh : hV = hFull := Prop_irrelevance _ _.
move: hMass; rewrite eh /open_euclidean_characteristic_current
  current_open_restriction_identity.
by [].
Qed.

End SubgraphCoreEndpointProjectedCurrent.
