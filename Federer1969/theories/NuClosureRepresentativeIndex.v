(** Federer (1969), 4.2.26, pp. 430–432. The balanced lift
    of a rectifiable class has its actual support in every
    compact carrier of the modular support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric EuclideanDistributionMeasureContext
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentMassSealed CurrentMassZeroDetection
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  RectifiableNeighbourhoodRetract MeasureRestriction
  FlatChainsModNuCongruence FlatChainsModNuRepresentative FlatChainsModNuRetract
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuSplit
  NuRepresentativeDefinition NuRepresentativeDecomposition NuRepresentativeMass
  NuRepresentativeVariation NuRepresentativePlaneRestriction
  NuDeformationTranslationVariation NuClosureVariationSupport
  FlatChainsModNuSlice CurrentFiniteMassRepresentation
  RectifiableCurrentApproximationUP LipschitzNeighbourhoodRetractUP
  NormalTopCoefficient NuDeformationApproximationSupportTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureRepresentativeIndex.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation IF := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation RectIn K :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull K).
Local Notation Balanced := (@nu_representative R h2 n Full hFull nu m).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu m).

(** Source for [nu_closure_balance_congruent]: the balancing
    decomposition on p. 430 gives a literal rectifiable
    representative of the same p. 424 congruence class. *)
Lemma nu_closure_balance_congruent (T : C) :
  (0 < nu)%N -> Rect T -> exists S : C, Balanced S /\ Cong T S.
Proof.
move=> hNu hT.
have [S [Q [hS [[J hJ] e]]]] :=
  @federer_4_2_26_representative_decomposition R h2 n m Full hFull nu hNu T hT.
exists S; split; first exact hS.
exists J; rewrite e addrAC subrr add0r scaler_nat.
apply: nu_flat_size_multiple.
exact: rectifiable_current_is_integral_flat_supported.
Qed.

Local Notation hBase := (@normal_top_base_interior R n).
Local Notation Interior :=
  (forall x, Full x -> norm_domain_interior NX Full x).

(** Source for [nu_closure_full_representative_mass]: transport the
    ambient full-domain proof in Federer 4.2.26, p. 430, between
    equal proofs of openness. *)
Lemma nu_closure_full_representative_mass (h : Interior)
    (T : @current_space R h2 n Full h m) :
  (0 < nu)%N -> @nu_representative R h2 n Full h nu m T ->
  @nu_mass R h2 n Full h nu m T = @CurrentMass.value R h2 n m Full h T.
Proof.
have eh : h = hBase := Prop_irrelevance _ _.
subst h.
exact: (@federer_4_2_26_representative_mass R h2 n m nu T).
Qed.

(** Source for [nu_closure_variation_support]: the closed restriction
    representing the original current has zero mass error when the
    ambient variation is concentrated on the compact, as in
    Federer 4.1.7, p. 358, and 4.2.26, p. 430. *)
Local Lemma nu_closure_variation_support (h : Interior) (A : set XT)
    (T : @current_space R h2 n Full h m)
    (hT : @is_integration_representable_current R h2 n m Full h T) :
  @is_rectifiable_current R h2 n Full h m T ->
  @CurrentOpenAmbientVariation.value R h2 n m Full h T hT
    (~` A) = 0%E ->
  compact A -> @current_support R h2 n Full h m T `<=` A.
Proof.
have eh : h = hBase := Prop_irrelevance _ _.
subst h; move=> hTR hVar hA.
have hClosed : @closed XT A := compact_closed
  (@metric_hausdorff R XT) hA.
pose W := @nu_closed_restriction R h2 n m T hT A hClosed.
have hW := @nu_closed_restriction_rectifiable R h2 n m T hT
  A hClosed hTR.
have hD := @nu_flat_global_rect_sub R h2 n Full hBase m T W hTR hW.
have hDRep := @current_finite_mass_representation R h2 n m Full hBase
  (T - W) (rectifiable_current_is_flat_finite_mass hD).2.
have hZero : @CurrentMass.value R h2 n m Full hBase (T - W) = 0%E.
  rewrite -(@current_open_ambient_variation_total R h2 n m Full hBase
    (T - W) hDRep).
  rewrite (@nu_closed_restriction_remainder_variation R h2 n m T hT
    A hClosed hDRep) /measure_restrict setIT.
  exact hVar.
have eTW : T = W.
  apply/eqP; rewrite -subr_eq0.
  by rewrite (@current_mass_zero_implies_zero R h2 n m Full hBase
    (T - W) hZero).
rewrite eTW.
exact: (@nu_closed_restriction_support R h2 n m T hT A hClosed).
Qed.

(** Source for [nu_closure_balanced_support_subset]: the support
    definition on p. 425, together with the variation equality for
    a minimal representative on p. 430 of Federer 4.2.26, places
    the ordinary support of a balanced lift in the modular support. *)
Lemma nu_closure_balanced_support_subset (T S : C) :
  (0 < nu)%N -> IF T -> (Mnu T < +oo)%E -> Balanced S -> Cong T S ->
  @current_support R h2 n Full hFull m S `<=` sptNu T.
Proof.
move=> hNu hT hMT hS hTS.
have hSF : IF S.
  have [J hJ] := hS.1.
  by exists J; exact: rectifiable_current_is_integral_flat_supported.
have [hSR [hSRep _]] := hS.
have hMass := @nu_closure_full_representative_mass hFull S hNu hS.
have eVar := @federer_4_2_26_representative_ambient_variation_eq
  R h2 n Full hFull nu m S hSRep hSR hMass.
have eMu := @nu_variation_congruence R h2 n Full hFull nu m T S hT hSF hMT hTS.
have hK := @nu_deformation_support_compact R h2 n Full hFull nu m T hT.
have hKE : @compact E (sptNu T).
  have hImage := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hK.
  by rewrite image_id in hImage.
have hSub : sptNu T `<=` sptNu T := @subset_refl X (sptNu T).
have hVar := @nu_closure_variation_of_supported R h2 n nu m T (sptNu T)
  hT hMT hKE hSub.
rewrite /nu_deformation_variation eMu eVar in hVar.
exact (@nu_closure_variation_support hFull (sptNu T) S hSRep hSR hVar hK).
Qed.

(** Source for [nu_closure_supported_representative]: Federer
    (4.2.16)^nu, p. 431. Once the global class has a rectifiable
    lift, its balanced lift is carried by the original compact. *)
Lemma nu_closure_supported_representative (K : Index) (T Y : C) :
  (0 < nu)%N -> @is_metric_lipschitz_neighbourhood_retract R XT Full (car K) ->
  IF T -> (Mnu T < +oo)%E -> sptNu T `<=` car K -> Rect Y -> Cong T Y ->
  exists S : C, RectIn K S /\ Balanced S /\ Cong T S.
Proof.
move=> hNu hRet hT hMT hSup hY hTY.
have [S [hS hYS]] := nu_closure_balance_congruent hNu hY.
have hTS := nu_congruent_trans hTY hYS.
have hSB := @nu_closure_balanced_support_subset T S hNu hT hMT hS hTS.
exists S; split; last by split.
apply: (proj2 (@rectifiable_neighbourhood_retract_index R h2 n Full hFull
  K hRet m S)).
split; first exact hS.1.
by move=> x hx; exact: hSup x (hSB x hx).
Qed.
End NuClosureRepresentativeIndex.
