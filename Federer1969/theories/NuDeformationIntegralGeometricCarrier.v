(** Federer (1969), 4.2.26, pp. 430--431. A rectifiable modular
    image carried by a small Hausdorff set has modular mass bounded
    by nu/2 times that Hausdorff measure. This supports the projection
    vanishing in the proof of 4.2.13 when using modular approximants. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric CurrentDomain CurrentDomainGeometry CurrentSpaces
  CurrentMassSealed
  CurrentFiniteMassRepresentation CurrentIntegrationCriterion
  CurrentSupportGeometry
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  RectifiableCurrentBasic IntegralCurrentUnionInclusions
  IntegralCurrentClassesUP
  MeasureUP MeasureBasic MeasureAlmostBasic MeasurePushforward HausdorffMeasure
  MeasureSupport RadonMeasureUP RadonSupport RadonPositiveCompactOpenContent
  CompactOpenContentUP CompactSupportDaniellSupport
  ExtendedRealBoundsUP IsotropyGroupTopology
  FlatChainsModNuSplit FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuRepresentative
  FlatChainsModNuWeakVariation
  FlatChainsModNuVariationMeasure FlatChainsModNuSupportEqual
  FlatChainsModNuSplitDifference
  NormalTopCoefficient NuRepresentativeDefinition NuRepresentativeMass
  NuRepresentativeDecomposition NuRepresentativeVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricCarrier.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation U := (@setT X).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).
Local Notation VV := (@nu_variation R h2 n U hU nu m).
Local Notation H := (@hausdorff_measure R E m).
Local Notation gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).

(** Source for [nu_deformation_integral_geometric_carrier_mass]: use
    the rectifiable representative and its exact modular variation
    in Federer 4.2.26, p. 430, to estimate the modular mass of a
    rectifiable class carried by a Borel set. *)
Lemma nu_deformation_integral_geometric_carrier_mass (T : C) (A : set XT) :
  (0 < nu)%N -> rect T ->
  (measure_measurable (VV T) [set x : UT | A (set_val x)]) ->
  VV T [set x : UT | ~ A (set_val x)] = 0%E ->
  (Mnu T <= ((nu%:R / 2)%R)%:E * H A)%E.
Proof.
move=> hNu hTR hA hOff.
have [S [Q [hSR [hQR eT]]]] :=
  @federer_4_2_26_representative_decomposition R h2 n m U hU nu hNu T hTR.
have hTI := rectifiable_current_is_integral_flat hTR.
have hSI := rectifiable_current_is_integral_flat hSR.1.
have hQI := rectifiable_current_is_integral_flat hQR.
have hCong : @nu_congruent R h2 n U hU nu m T S.
  have [J hQJ] := hQI.
  exists J; rewrite eT addrAC subrr add0r scaler_nat.
  exact: nu_flat_size_multiple hQJ.
have hM := @federer_4_2_26_representative_mass R h2 n m nu S hNu hSR.
have [J hSJ] := hSR.1.
have hSF := rectifiable_current_finite_mass hSJ.
have hS := @current_finite_mass_representation R h2 n m U hU S hSF.
have eV := @federer_4_2_26_representative_ambient_variation_eq R h2 n U hU
  nu m S hS hSR.1 hM.
have hTF : (Mnu T < +oo)%E.
  by rewrite (federer_4_2_26_mass_congruence hCong) hM.
have eVV := nu_variation_congruence hTI hSI hTF hCong.
have [hm [_ ht]] := nu_variation_total hTI hTF.
have hVA : Mnu T = VV T [set x : UT | A (set_val x)].
  by rewrite -ht (hA setT) setTI setTD hOff adde0.
have hGA : gamma S hS A = VV T [set x : UT | A (set_val x)].
  by rewrite -eV -eVV /measure_pushforward.
rewrite hVA -hGA.
exact: (@nu_representative_bound R h2 n U hU nu m S hSR hS A).
Qed.
(** Source for [nu_deformation_integral_geometric_carried]: the
    exact modular support in Federer 4.2.26, p. 427, interpreted as
    Radon support by the open-set formula of 2.5.14, p. 107. *)
Lemma nu_deformation_integral_geometric_carried (T : C) (A : set XT) :
  @is_integral_flat_current R h2 n U hU m T -> (Mnu T < +oo)%E ->
  @current_support R h2 n U hU m T `<=` A ->
  VV T [set z : UT | ~ A (set_val z)] = 0%E.
Proof.
move=> hTF hM hA.
have [J [Rs [hR [hTJ hRs]]]] := nu_variation_data nu hTF.
have [hm [hr [hRep _]]] :=
  federer_4_2_26_variation_measure_total hR hTF hTJ hRs hM.
pose rho := nu_weak_variation_measure hR.
pose F := nu_weak_variation_limit hR.
have eV : VV T = rho := nu_variationE hR hTF hM hTJ hRs.
have hEq := federer_4_2_26_weak_variation_support_eq hR hTF hTJ hRs hM.
have hSupp : measure_support rho `<=` compact_support_daniell_support F.
  move=> z hz; apply: contrapT => hn.
  have hOpen : (~` compact_support_daniell_support F) z := hn.
  move: hOpen; rewrite /compact_support_daniell_support setCK.
  move=> [W [hW hTest] hzW].
  have hC := @radon_positive_compact_open_content R UT rho hm hr F
    (@current_domain_locally_compact R n U hU) (fun f hf => hRep f hf.1).
  have hZero : rho W = 0%E.
    have hle : (rho W <= 0)%E.
      refine (@extended_real_supremum_least R _ _ (hC W hW) 0%E _).
      move=> b [f [hf ->]].
      by rewrite (hTest f hf.1 hf.2.2).
    apply/eqP; rewrite eq_le hle /=; exact: measure_nonnegative hm W.
  move: hz; rewrite measure_support_formula=> hNo.
  by apply: hNo; exists W.
rewrite eV.
apply: (measure_null_subset hm _ (radon_support_complement_null hm hr)).
move=> z hz hs; apply: hz; apply: hA.
have hh := hSupp z hs.
rewrite hEq in hh.
exact: (@federer_4_2_26_support_subset R h2 n U hU nu m T
  hTF (set_val z) hh).
Qed.

(** Source for [nu_deformation_integral_geometric_support_mass]: a
    rectifiable modular image with actual support in a closed set
    inherits the representative bound in Federer 4.2.26, p. 430. *)
Lemma nu_deformation_integral_geometric_support_mass (T : C) (A : set XT) :
  (0 < nu)%N -> rect T -> closed A ->
  @current_support R h2 n U hU m T `<=` A ->
  (Mnu T <= ((nu%:R / 2)%R)%:E * H A)%E.
Proof.
move=> hNu hTR hA hTA.
have [J hTJ] := hTR.
have hTF := rectifiable_current_is_integral_flat hTR.
have hMF := le_lt_trans (nu_mass_le_rect_mass nu hTJ)
  (rectifiable_current_finite_mass hTJ).
have [_ [hr _]] := nu_variation_total hTF hMF.
apply: (nu_deformation_integral_geometric_carrier_mass hNu hTR).
  apply: nu_radon_closed_measurable hr _.
  apply: closed_openC.
  exact: ((@continuous_closedP UT XT set_val).1
    (@set_type_val_continuous XT U) A hA).
exact: nu_deformation_integral_geometric_carried hTF hMF hTA.
Qed.
End NuGeometricCarrier.
