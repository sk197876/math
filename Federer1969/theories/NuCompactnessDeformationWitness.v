(** Federer (1969), 4.2.9, p. 406, and 4.2.26, pp. 431–432.
    For all inputs in the fixed compact, the unit deformation
    starts in a common compact retract after inverse dilation. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet VectorSetSum
  EuclideanLebesgueDimensions MeasureBasic LipschitzNeighbourhoodRetractUP
  CompactLipschitzRetractEnlargement EuclideanClosedSupportTube
  CurrentSpaces CurrentBoundary CurrentDilation CurrentSupportGeometry
  CurrentLipschitzCompactImage IntegralCurrentClassesUP
  FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuNormalMass FlatChainsModNuInterior
  DeformationTheorem DeformationTheoremDilation DeformationTheoremSupport
  DeformationTheoremStatement NuDeformationStatement
  NuDeformationUnitZeroBase NuDeformationUnitPositiveBase
  NuDeformationTrivial NuDeformationRescaleDilation
  NuCompactnessFlatError NuCompactnessDeformationData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessDeformationWitness.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation IF K m :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m K).
Local Notation GIF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation gamma m := (@deformation_theorem_constant R n m).
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Dil m e he T := (@current_dilation R h2 n m e he T).
Local Notation Def K m := (@nu_compactness_bounded_deformation R h2 n nu K m).

(** Source for [compact_image]: the reduction to unit mesh
    in Federer 4.2.9, p. 406, dilates each compact carrier.
    Here the supporting definition takes the actual image. *)
Local Definition compact_image (d : R) :=
  @current_lipschitz_compact_image R n n Full Full hFull
    (current_dilation_map d) (@current_dilation_image R n d)
    (@deformation_dilation_local R n d).

(** Source for [compact_tube]: the support width in Federer
    4.2.9(4), p. 406, is 2n at unit scale. This compact
    neighbourhood bounds the ordinary cubical supports. *)
Local Definition compact_tube (J : Index) : Index :=
  @Build_smooth_compact_set R X NX hNX Full (tube (car J))
    (fun _ _ => Logic.I)
    (@deformation_tube_compact R n (car J) _ (smooth_compact_is_compact J)).

(** Source for [dilate_support]: scale the support in the
    reduction of Federer 4.2.9, p. 406. This supports the
    common cubical carrier needed on p. 432. *)
Local Lemma dilate_support e (he : 0 < e) m (T : C m) (J : Index) :
  spt m T `<=` car J -> spt m (Dil m e he T) `<=` car (compact_image e J).
Proof.
move=> hJ y /deformation_dilation_support [x hx <-].
rewrite current_lipschitz_compact_image_carrier.
by exists x; [exact: hJ x hx | rewrite current_dilation_mapE].
Qed.

(** Source for [null_empty]: Federer 4.2.7(1), p. 405,
    permits selecting an admissible translation outside a
    null set. The compactness construction has no extra
    null set to exclude. *)
Local Lemma null_empty : Leb set0 = 0%E.
Proof. exact: (measure_empty (euclidean_lebesgue_is_measure R n)). Qed.

(** Source for [nu_compactness_bounded_deformation_exists]: take
    a common retract for the deformations in Federer 4.2.26,
    p. 431. Scaling back to the chosen mesh preserves the
    cubical carrier and leaves one power of the scale in each
    mass estimate for the terms used on p. 432. *)
Theorem nu_compactness_bounded_deformation_exists (K : Index) m :
  (0 < nu)%N -> Def K m.
Proof.
move=> hNu.
have hTriv : n = 0%N -> Def K 0%N.
  move=> hn0.
  subst n; move=> e he.
  exists K=> T hT hMT.
  have h := @nu_deformation_zero_ambient R h2 nu e T (ex_intro _ K hT) he.
  have [hPoly hSF hDec] := nu_deformation_zero_parts h.
  have [_ hMS] := nu_deformation_zero_mass h.
  exists T, 0; split=> //; split.
  - exact: nu_flat_support_in hT.
  - exact: nu_deformation_zero_skeleton h.
  apply: (@nu_compactness_unscale_step_mass R _ _ _ e 0%N he).
  by rewrite expr0 expr1 invr1 mule1.
move=> e he.
have hi : 0 < e^-1 by rewrite invr_gt0.
pose K' := compact_image e^-1 K.
have [J [hIn hRet]] := @compact_lipschitz_retract_enlargement R n Full hFull K'.
pose D := compact_image e (compact_tube J).
have hInside d (T : C d) : IF K d T ->
    forall x, spt d (Dil d e^-1 hi T) x -> Int (car J) x.
  move=> hT x hx; apply: hIn.
  exact: (@dilate_support e^-1 hi d T K (nu_flat_support_in hT) x hx).
case: m => [|j].
  case: (posnP n) => [hn0|hn].
    exact: (hTriv hn0 e he).
  exists D=> T hT hMT.
  have hTF : GIF 0%N T by exists K.
  pose T' := Dil 0%N e^-1 hi T.
  have hTF' := nu_deformation_dilation_integral_flat hi hTF.
  have hNT' := nu_deformation_dilation_normal_mass_finite hi hTF hMT.
  have [CC [L [Y [a [P [S [hY hBase]]]]]]] :=
    @nu_deformation_zero_unit_base R h2 n hn nu hNu J hRet
      T' hTF' (hInside _ _ hT) hNT' set0 null_empty.
  have [_ [_ [_ [_ [_ [_ [_ [hP [hGrid [hSP [hDec
    [_ [hSL [_ [hMS _]]]]]]]]]]]]]]] := hBase.
  have hSF : GIF 1%N S by exists L; exact: hSL.1.
  exists (Dil 0%N e he P), (Dil 1%N e he S); split.
  - exact: (deformation_dilation_integral_polyhedral he hP).
  - exact: (nu_deformation_dilation_integral_flat he hSF).
  - have hC := nu_deformation_dilation_congruent he hDec.
    by rewrite /T' (deformation_dilation_cancel he hi)
      deformation_dilation_add -deformation_dilation_boundary in hC.
  split.
  - exact: (@dilate_support e he _ P (compact_tube J) hSP).
  - exact: (@deformation_dilation_skeleton R h2 n e he 0%N 0%N P hGrid).
  have hMT' := @nu_deformation_dilation_mass R h2 n nu e^-1 hi 0%N T hTF.
  rewrite expr0 mul1e in hMT'.
  have hS' := @nu_deformation_dilation_mass R h2 n nu e he 1%N S hSF.
  rewrite hS' expr1.
  have he0 : (0 <= e%:E)%E by rewrite lee_fin; exact: ltW he.
  have hM := lee_wpmul2l he0 hMS.
  by rewrite /T' hMT' muleA -EFinM mulrC in hM.
case: (ltnP j n) => [hj|hj].
  exists D=> T hT hNT.
  have hTF : GIF j.+1 T by exists K.
  pose T' := Dil j.+1 e^-1 hi T.
  have hTF' := nu_deformation_dilation_integral_flat hi hTF.
  have hNT' := nu_deformation_dilation_normal_mass_finite hi hTF hNT.
  have [CC [L [Rs [Qs [a [phi [P [Q [S [hR [hQ hBase]]]]]]]]]]] :=
    @nu_deformation_positive_unit_base R h2 n nu j hj hNu J hRet
      T' hTF' (hInside _ _ hT) hNT' set0 null_empty.
  have [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ hAfter]]]]]]]]]]]]] := hBase.
  have [hP [hGrid [hBGrid [hSP [hDec [_ [_ [hQL [hSL [hMass _]]]]]]]]]] :=
    hAfter.
  have [_ _ hMQ hMS] := hMass.
  have hQF : GIF j.+1 Q by exists L; exact: hQL.1.
  have hSF : GIF j.+2 S by exists L; exact: hSL.1.
  exists (Dil j.+1 e he P), (Dil j.+1 e he Q), (Dil j.+2 e he S); split.
  - exact: (deformation_dilation_integral_polyhedral he hP).
  - exact: (nu_deformation_dilation_integral_flat he hQF).
  - exact: (nu_deformation_dilation_integral_flat he hSF).
  - have hC := nu_deformation_dilation_congruent he hDec.
    by rewrite /T' (deformation_dilation_cancel he hi)
      !deformation_dilation_add -deformation_dilation_boundary in hC.
  split.
  - exact: (@dilate_support e he _ P (compact_tube J) hSP).
  - exact: (@deformation_dilation_skeleton R h2 n e he j.+1 j.+1 P hGrid).
  - rewrite (deformation_dilation_boundary he).
    exact: (@deformation_dilation_skeleton R h2 n e he j j (Bd j P) hBGrid).
  - have hBT := nu_global_boundary_integral_flat hTF.
    have eBT := @nu_deformation_dilation_mass_inverse R h2 n nu e hi
      j (Bd j T) hBT.
    have eQ := @nu_deformation_dilation_mass_scaled R h2 n nu e he j.+1 Q hQF.
    apply: (@nu_compactness_unscale_step_mass R _ _ _ e j he).
    by rewrite eQ -eBT /T' -(deformation_dilation_boundary hi).
  have eT := @nu_deformation_dilation_mass_inverse R h2 n nu e hi j.+1 T hTF.
  have eS := @nu_deformation_dilation_mass_scaled R h2 n nu e he j.+2 S hSF.
  apply: (@nu_compactness_unscale_step_mass R _ _ _ e j.+1 he).
  by rewrite eS -eT.
exists K=> T _ _.
have hDim : (n < j.+1)%N by rewrite ltnS.
have h := @nu_deformation_above_dimension R h2 n nu j e T hDim.
have [hP hQ hS hDec] := nu_deformation_positive_parts h.
have [_ _ hMQ hMS] := nu_deformation_positive_mass h.
have [hGrid hBGrid] := nu_deformation_positive_skeleton h.
exists 0, 0, 0; split=> //; split=> //.
- by move=> x /deformation_zero_current_support.
- exact: (@nu_compactness_unscale_step_mass R _ _ _ e j he hMQ).
exact: (@nu_compactness_unscale_step_mass R _ _ _ e j.+1 he hMS).
Qed.
End NuCompactnessDeformationWitness.
