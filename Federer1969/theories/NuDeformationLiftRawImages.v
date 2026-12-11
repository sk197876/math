(** Federer (1969), 4.2.2, pp. 397–398, and 4.2.26, p. 431.
    The actual open-domain images of rectifiable positive cuts
    have controlled supports and ordinary masses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentMassSealed CurrentIntegrationCriterion
  CurrentOpenRestriction CurrentRadonSupport
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP MeasureUP MeasureBasic
  MeasureAlmostBasic
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentPushforward AdmissibleDeformationIntervalProductRectifiable
  AdmissibleDeformationChainRectifiableReduction
  AdmissibleDeformationUP AdmissibleDeformationSuperlevel
  AdmissibleDeformationImage AdmissibleDeformationImageMass
  AdmissibleDeformationChainImage CubicalRetraction CubicalRetractionSymmetry
  DeformationTheoremWeight DeformationTheoremSupport
  DeformationTheoremMass EuclideanClosedSupportTube
  NuDeformationRectifiableImageCutoffs NuDeformationRectifiableImageChain
  NuDeformationCompactWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftRawImages.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation M m := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Rep m :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation Rect m := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation RectK m K :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull K).
Local Notation UT := (current_domain R n Full).
Variables p i : nat.
Hypotheses (hp : (p <= n)%N) (hpi : (p <= i)%N) (hi : (i <= n)%N).
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation v := (@deformation_weight R n p a).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation u d x := (@cubical_retraction_weight R n d (x + a)).
Local Notation g d := (@deformation_map R n d a).
(** Source for [hfLiftRawImages]: Federer 4.2.26, p. 431,
    the admissibility witness for the earlier deformation map. *)
Let hfLiftRawImages := @deformation_map_admissible R n p i a hn hp hpi (leqW
  hi).
(** Source for [hgLiftRawImages]: Federer 4.2.26, p. 431,
    the admissibility witness for the next deformation map. *)
Let hgLiftRawImages := @deformation_map_admissible R n p i.+1 a hn hp (leqW
  hpi) hi.
Local Notation W := (admissible_domain v).
Local Notation hW := (@admissible_domain_interior R n v hv).
Local Notation hWFull := (fun (x : X) (_ : W x) => (Logic.I : Full x)).
Local Notation trace T :=
  (@current_open_restriction R h2 n p W Full hW hFull hWFull T).
Local Notation flatTrace T := (@is_flat_current R h2 n p W hW (trace T)).
Local Notation push :=
  (@admissible_image R h2 n n v hv (g i) hfLiftRawImages p).
Local Notation step :=
  (@admissible_chain_image R h2 n n v hv (g i) (g i.+1) hfLiftRawImages
  hgLiftRawImages p).
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).

(** Source for [cube_weight_positive]: Federer 4.2.26, p. 431,
    a positive-level cut avoids the singular set. *)
Local Lemma cube_weight_positive x : W x -> 0 < u p x.
Proof.
have hInv : 0 < (n%:R : R)^-1 by rewrite invr_gt0 ltr0n.
change ((0 < v x) -> 0 < u p x).
by rewrite /deformation_weight (pmulr_lgt0 _ hInv).
Qed.

(** Source for [nu_deformation_raw_rectifiable_trace]:
    the flat open-domain trace needed for the images of
    Federer 4.2.2, p. 397, for the rectifiable lift on p. 431. *)
Lemma nu_deformation_raw_rectifiable_trace (T : C p) :
  Rect p T -> spt p T `<=` W -> flatTrace T.
Proof.
move=> hR hS.
have [J hJ] := @nu_admissible_rectifiable_open_trace R h2 n p v hv T hR hS.
exists J; exact: rectifiable_current_flat_supported hJ.
Qed.

(** Source for [nu_deformation_raw_rectifiable_images]:
    rectifiability and the displacement bounds of Federer
    4.1.24, p. 380, and 4.2.9, p. 407, for the two actual
    images of an ordinary finite cut in 4.2.26, p. 431. *)
Lemma nu_deformation_raw_rectifiable_images (K : smooth_compact_set hNX Full)
    (T : C p) :
  RectK p K T -> spt p T `<=` W ->
  [ /\ Rect p (push T), Rect p.+1 (step T),
    spt p (push T) `<=` tube (smooth_compact_carrier K) &
    spt p.+1 (step T) `<=` tube (smooth_compact_carrier K) ].
Proof.
move=> hKT hS.
have hR : Rect p T by exists K.
have [J hJ] := @nu_admissible_rectifiable_open_trace R h2 n p v hv
  T hR hS.
have hFlat : flatTrace T.
  exists J; exact: rectifiable_current_flat_supported hJ.
pose hF := @admissible_function_local R n n v (g i) hfLiftRawImages.
pose hG := @admissible_function_local R n n v (g i.+1) hgLiftRawImages.
pose hImage j (x : X) (_ : W x) := (Logic.I : Full (g j x)).
have hCar x : spt p T x -> smooth_compact_carrier K x.
  exact: (rectifiable_current_support hKT).
split.
- rewrite (@admissible_image_value R h2 n n v hv (g i) hfLiftRawImages p T
  hFlat).
  eexists; exact: (@rectifiable_current_lipschitz_pushforward R h2 n n p
    W Full hW hFull (g i) (hImage i) hF J _ hFlat hJ).
- rewrite (@admissible_chain_image_value R h2 n n v hv
    (g i) (g i.+1) hfLiftRawImages hgLiftRawImages p T hFlat).
  exact: (@current_lipschitz_affine_chain_rectifiable R h2 n n W Full
    hW hFull (g i) (g i.+1) hF hG p _ hFlat (fun _ _ _ _ => Logic.I)
    (@current_time_product_rectifiable_law_holds R h2 n) (ex_intro _ J hJ)).
- move=> y /(admissible_image_support hFlat) [x [hxW hxS] <-].
  apply: (@deformation_tube_member R n (smooth_compact_carrier K)
    x (g i x) hn (hCar x hxS)).
  exact: (@deformation_map_displacement R n p i a x hpi (leqW hi)
    (cube_weight_positive hxW) ha).
move=> y /(admissible_chain_image_support hFlat) [t [x [ht hxW hxS <-]]].
apply: (@deformation_tube_member R n (smooth_compact_carrier K)
  x _ hn (hCar x hxS)).
exact: (@deformation_segment_displacement R n p i a x t hpi hi
  (cube_weight_positive hxW) ha ht).
Qed.

(** Source for [nu_deformation_raw_rectifiable_positive_mass]:
    at a positive cutoff r the reciprocal weight is bounded
    by r^-p. The original image and affine-chain estimates
    of Federer 4.2.2, p. 397, therefore give ordinary mass
    continuity on fixed cuts in 4.2.26, p. 431. *)
Lemma nu_deformation_raw_rectifiable_positive_mass (T : C p)
    (hT : Rep p T) r :
  Rect p T -> 0 < r -> (forall x, spt p T x -> r <= v x) ->
  (M p (push T) <= (r^-1 ^+ p)%:E * M p T)%E /\
  (M p.+1 (step T) <= (n%:R * (r^-1 ^+ p))%:E * M p T)%E.
Proof.
move=> [K hK] hr hV.
have hM := rectifiable_current_finite_mass hK.
have hS x : spt p T x -> W x.
  move=> hx; exact: lt_le_trans hr (hV x hx).
have hFlat : @is_flat_current R h2 n p Full hFull T.
  exists K; exact: rectifiable_current_flat_supported hK.
have hWFlat := @admissible_restriction_flat R h2 n v hv p T hFlat hS.
have hWBound := @nu_deformation_compact_weight_bound R h2 n p v T hT
  r hr hV.
split.
  rewrite (@admissible_image_value R h2 n n v hv (g i) hfLiftRawImages p T
  hWFlat).
  exact: le_trans (@admissible_image_mass_bound R h2 n n v hv (g i)
  hfLiftRawImages
    p T hT hM hS hWFlat) hWBound.
have hBound := @admissible_chain_image_mass_bound R h2 n n v hv
  (g i) (g i.+1) hfLiftRawImages hgLiftRawImages p T hT hFlat hM hS.
apply: le_trans hBound _.
pose mu := @NormalisedCurrent.measure R h2 n p Full hFull T hT.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull T hT)).
have hNull : mu [set z : UT | v (set_val z) = 0] = 0%E.
  apply: (measure_null_subset hm _ (current_radon_outside_support_null hT)).
  move=> z hz hSupp; have h := hV (set_val z) hSupp.
  by move: h; rewrite hz leNgt hr.
have hnR : 0 < (n%:R : R) by rewrite ltr0n.
have hDisp x : W x -> spt p T x -> NX (g i.+1 x - g i x) <= n%:R.
  move=> hxW _.
  have hx := lt_le_trans (cube_weight_positive hxW)
    (cubical_retraction_weight_le (x + a) hpi).
  exact: le_trans (deformation_map_step_displacement hi hx ha)
    (deformation_sqrt_le R hn).
have hWeight := @nu_admissible_rectifiable_chain_weight_bound
  R h2 n n p v hv (g i) (g i.+1) T hT n%:R hNull hnR hDisp.
apply: le_trans hWeight _.
have hnE : (0 <= (n%:R : R)%:E)%E by rewrite lee_fin ler0n.
have hScaled := lee_wpmul2l hnE hWBound.
rewrite muleA -EFinM in hScaled.
exact hScaled.
Qed.
End NuDeformationLiftRawImages.
