(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    Split each positive superlevel image into the image in a closed
    tube and the exterior image. The former uses modular Hausdorff
    control and the latter the actual ordinary weighted mass. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed NormalCurrentsUP
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMeasurableRestriction CurrentMeasurableRestrictionIntersection
  CurrentMeasurableRestrictionSupport CurrentMeasurableRestrictionWhole
  CurrentSlicesUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  FlatCurrentsUP CurrentOpenRestriction AdmissibleDeformationUP
  AdmissibleDeformationImage AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforward
  AdmissibleDeformationCurrentFacts IntegralGeometricDeformationKill
  AdmissibleDeformationRectifiableIndex RectifiableCurrentBasic
  FlatChainsModNuSplit FlatChainsModNuSlice FlatChainsModNuMass
  FlatChainsModNuMassApprox MeasureUP MeasureBasic MeasureFiniteClosure
  HausdorffMeasure MeasureDensity SummableRealFunctionUP TopologicalBorel
  IsotropyGroupTopology
  CurrentSliceNormal NuDeformationRectifiableImageCutoffs
  NuDeformationIntegralGeometricNearImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricProjectionCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation rep :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation H := (@hausdorff_measure R ET m).
Variable v : X -> R.
Hypothesis hv : is_admissible_weight v.
Variable f : X -> X.
Hypothesis hf : is_admissible_function v f.
Local Notation W := (admissible_domain v).
Local Notation hW := (@admissible_domain_interior R n v hv).
Local Notation Im := (@admissible_image R h2 n n v hv f hf m).
Local Notation sup r := (@current_slice_strict_superlevel R n Full v r).
Local Notation trace P := (@current_open_restriction R h2 n m W Full
  hW hFull (fun _ _ => Logic.I) P).
Variable T : C.
Hypothesis hTd : is_admissible_degree_current v T.
Local Notation hR := hTd.1.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hR).
Local Notation hc := (@admissible_weight_continuous R n v hv).
Local Notation hSup r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull v hc m T hR r).
Local Notation res A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hR A hA).
Local Notation pre B := ([set x : UT | B (set_val x)]).
Local Notation Tr := (@nu_admissible_rectifiable_cutoff R h2 n m v hv T hR).
Local Notation weight := (real_total_integrand
  (fun x : UT => admissible_weight_power v m (set_val x))).
Local Notation psi := (measure_with_density mu weight).

(** Source for [nu_deformation_integral_geometric_projection_cut_mass]:
    the two images in the proof of 4.2.13, p. 410, at positive cutoff.
    A near tube substitutes for its null compact core for modular
    approximants in 4.2.26, p. 431. Each restriction is literal. *)
Lemma nu_deformation_integral_geometric_projection_cut_mass
    (B D : set XT) r :
  (0 < nu)%N -> rect T -> 0 < r -> closed B ->
  (spt T `&` [set x : XT | r <= v x] `&` B) `<=` D -> D `<=` W ->
  @closed XT (f @` D) ->
  (Mnu (Im (Tr r)) <= ((nu%:R / 2)%R)%:E * H (f @` D) +
    psi (sup r `&` ~` pre B))%E.
Proof.
move=> hNu hRect hr hB hDep hDW hImageClosed.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hR)).
have hBO : closed (pre B).
  exact: ((@continuous_closedP UT XT set_val).1
    (@set_type_val_continuous XT Full) B hB).
have hBM := @current_slice_borel_set_measurable R h2 n Full hFull m T hR
  (pre B) (closed_borel_set hBO).
have hBMc := measure_measurable_complement hBM.
have hA1 := measure_measurable_intersection hm (hSup r) hBM.
have hA2 := measure_measurable_intersection hm (hSup r) hBMc.
pose T1 := res (sup r `&` pre B) hA1.
pose T2 := res (sup r `&` ~` pre B) hA2.
have hS : rep (Tr r) := current_measurable_restriction_representable (hSup r).
have hBS := @current_measurable_restriction_set_measurable R h2 n m Full
  hFull T hR (sup r) (hSup r) hS (pre B) hBM.
have hBcS := @current_measurable_restriction_set_measurable R h2 n m Full
  hFull T hR (sup r) (hSup r) hS (~` pre B) hBMc.
have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull (Tr r) hS (pre B) (~` pre B) hBS hBcS.
have e1 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hR (sup r) (hSup r) hS (pre B) hBM hBS hA1.
have e2 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hR (sup r) (hSup r) hS (~` pre B) hBMc hBcS hA2.
have hsplit : Tr r = T1 + T2.
  rewrite /T1 /T2 -e1 -e2; apply: hPair=> z.
  by split=> [hz hn|hz]; [exact: hn hz|apply: contrapT].
have hRR : rect (Tr r) :=
  @nu_admissible_rectifiable_cutoff_rectifiable R h2 n m v hv T hR r hRect.
have hR2 : rect T2.
  rewrite /T2 -e2.
  exact: (@rectifiable_current_open_restriction R h2 n Full hFull m
    (Tr r) hS (~` B) (closed_openC hB) hBcS hRR).
have hR1 : rect T1.
  have -> : T1 = Tr r - T2 by rewrite hsplit addrK.
  exact: nu_flat_global_rect_sub hRR hR2.
have hflat (A : set UT) (hA : measure_measurable mu A) :
    A `<=` sup r -> @is_flat_current R h2 n m W hW (trace (res A hA)).
  move=> hAr; apply: (admissible_restriction_flat hv).
    exact: (admissible_restriction_flat_mass (hN := hTd.1) hA).1.
  move=> x /(admissible_restriction_support_level hv (hAd := hTd) hAr) hx.
  exact: lt_le_trans hr hx.
have e3 : T2 = Tr r - T1 by rewrite hsplit addrAC subrr add0r.
have hImageSplit : Im (Tr r) = Im T1 + Im T2.
  rewrite e3 (admissible_image_sub hf (hflat _ (hSup r) (fun _ hz => hz))
    (hflat _ hA1 (@subIsetl _ _ _))).
  by rewrite addrC subrK.
have hN : spt T1 `<=` D.
  move=> x hx; apply: hDep; split.
  - split; first exact: current_measurable_restriction_support_subset hx.
    exact: (admissible_restriction_support_level hv (hAd := hTd)
      (hA := hA1) (@subIsetl _ _ _) hx).
  exact: (@integral_geometric_restriction_support_closed R h2 n m T hR
    B (sup r `&` pre B) hA1 hB (@subIsetr _ _ _) x hx).
have hFarW : spt T2 `<=` W.
  move=> x /(admissible_restriction_support_level hv (hAd := hTd)
    (hA := hA2) (@subIsetl _ _ _)) hx.
  exact: lt_le_trans hr hx.
have hNear := nu_deformation_integral_geometric_near_image_mass hv hf
  hNu hR1 hN hDW hImageClosed.
have hImg1 := nu_deformation_integral_geometric_rectifiable_image hv hf hR1
  (subset_trans hN hDW).
have hImg2 := nu_deformation_integral_geometric_rectifiable_image
  hv hf hR2 hFarW.
have [J hJ] := hImg2.
have hFar := admissible_restriction_image_mass hv hf (hAd := hTd) hA2 hr
  (@subIsetl _ _ _).
rewrite hImageSplit.
apply: le_trans (federer_4_2_26_mass_subadditive nu
  (rectifiable_current_is_integral_flat hImg1)
  (rectifiable_current_is_integral_flat hImg2)) _.
exact: leeD hNear (le_trans (nu_mass_le_rect_mass nu hJ) hFar).
Qed.
End NuGeometricProjectionCut.
