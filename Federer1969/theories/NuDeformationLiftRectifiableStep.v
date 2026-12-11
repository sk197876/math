(** Federer (1969), 4.2.2, pp. 397–398, and 4.2.26, p. 431.
    The actual rectifiable lift has a cubical homotopy step,
    given by the ordinary mass limit of its positive cuts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion CurrentSupportGeometry CurrentSlicesUP
  NormalisedCurrentSealed IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationRectifiableIndex
  AdmissibleDeformationChainImage
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremSupport DeformationTheoremTranslation
  EuclideanClosedSupportTube CubicalRetraction CubicalRetractionSymmetry
  NuDeformationCutoffIntegral NuDeformationTranslationIntegral
  NuDeformationRectifiableImageChain NuDeformationRectifiableImageCutoffs
  NuDeformationLiftRawImages NuDeformationLiftRawCutComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftRectifiableStep.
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
Local Notation Rep m :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation Rect m := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation RectK m K :=
  (@is_rectifiable_current_supported_in R h2 n m Full hFull K).
Local Notation UT := (current_domain R n Full).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables p i : nat.
Hypotheses (hp : (p <= n)%N) (hpi : (p <= i)%N) (hi : (i <= n)%N).
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation v := (@deformation_weight R n p a).
Local Notation hv := (@deformation_weight_admissible R n p a).
Local Notation u x := (@cubical_retraction_weight R n p (x + a)).
Local Notation g d := (@deformation_map R n d a).
(** Source for [hfLiftRectifiableStep]: Federer 4.2.26, p. 431,
    the admissibility witness for the earlier deformation map. *)
Let hfLiftRectifiableStep := @deformation_map_admissible R n p i a hn hp hpi
  (leqW hi).
(** Source for [hgLiftRectifiableStep]: Federer 4.2.26, p. 431,
    the admissibility witness for the next deformation map. *)
Let hgLiftRectifiableStep := @deformation_map_admissible R n p i.+1 a hn hp
  (leqW hpi) hi.
Local Notation cut T hT r :=
  (@nu_deformation_superlevel_cut R h2 n v hv p T hT r).
Local Notation raw :=
  (@admissible_chain_image R h2 n n v hv (g i) (g i.+1) hfLiftRectifiableStep
  hgLiftRectifiableStep p).
Local Notation lift T hT := (@nu_admissible_rectifiable_deformation_chain
  R h2 n n p v hv (g i) (g i.+1) hfLiftRectifiableStep hgLiftRectifiableStep
  T hT).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation tube A := (@euclidean_closed_support_tube R n A (2 * n%:R)).
Variables K CC L : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Hypothesis hL : forall x, tube (car CC) x -> Int (car L) x.

(** Source for [nu_deformation_lift_raw_step_supported]:
    the ordinary step of a rectifiable positive cut has the
    displacement bound of Federer 4.2.9, p. 407. The fixed
    target compact is used in 4.2.26, p. 431. *)
Lemma nu_deformation_lift_raw_step_supported (T : C p) (hT : Rep p T) r :
  RectK p K T -> 0 < r ->
  RectK p.+1 L (raw (cut T hT r)) /\
  spt p.+1 (raw (cut T hT r)) `<=` tube (car CC).
Proof.
move=> hTK hr.
have hTR : Rect p T by exists K.
have hC := @nu_admissible_rectifiable_cutoff_rectifiable R h2 n p v hv
  T hT r hTR.
have hCC : RectK p CC (cut T hT r).
  apply: (rectifiable_current_interior_index hC) => x hx; apply: hKC.
  apply: (@rectifiable_current_support R h2 n p Full hFull K T hTK x).
  exact: current_measurable_restriction_support_subset hx.
have hV x : spt p (cut T hT r) x -> admissible_domain v x.
  move=> hx; exact: lt_le_trans hr
    (@nu_deformation_cubical_cut_support_level R h2 n p a T hT r x hx).
have [_ hR _ hS] := @nu_deformation_raw_rectifiable_images
  R h2 n hn p i hp hpi hi a ha CC (cut T hT r) hCC hV.
split; last exact hS.
apply: (rectifiable_current_interior_index hR) => x hx.
exact (@hL x (@hS x hx)).
Qed.

(** Source for [nu_deformation_lift_rectifiable_step_laws]:
    the finite actual weight of the rectifiable lift gives
    its ordinary cutoff limit and rectifiability in the
    fixed compact of the deformation on p. 431. *)
Lemma nu_deformation_lift_rectifiable_step_laws (T : C p) (hT : Rep p T) :
  RectK p K T -> (W (deformation_variation hT) p a < +oo)%E ->
  @is_admissible_limit R h2 n p.+1 Full hFull
    (fun r => raw (cut T hT r)) (lift T hT) /\
  RectK p.+1 L (lift T hT).
Proof.
move=> hTK hFin.
have hRT : Rect p T by exists K.
have [hm hr] := deformation_variation_laws hT.
have hI := (nu_deformation_weighted_integral_laws p a hm hr).1.
have [hZero hIu] := @deformation_translation_bound R h2 n p a p T hT
  _ hI hFin.
have hJu := le_lt_trans hIu hFin.
pose mu := @NormalisedCurrent.measure R h2 n p Full hFull T hT.
have hZeroV : mu [set z : UT | v (set_val z) = 0] = 0%E.
  have e : [set z : UT | v (set_val z) = 0] =
      [set z : UT | u (set_val z) = 0].
    apply/seteqP; split=> z.
    - rewrite /deformation_weight=> /eqP.
      by rewrite mulf_eq0 invr_eq0 pnatr_eq0
        (negbTE (lt0n_neq0 hn)) orbF=> /eqP.
    move=> hz.
    change (v (set_val z) = 0).
    by rewrite /deformation_weight hz mul0r.
  by rewrite e.
have hBound := @deformation_weight_integral_le R h2 n p p a p T hT
  hn (leqnn p) hZero.
have hJV : (admissible_weight_integral v hT p < +oo)%E.
  apply: le_lt_trans hBound _; apply: lte_mul_pinfty=> //.
  by rewrite lee_fin exprn_ge0 ?ler0n.
have [hLim [hR [_ _]]] := @nu_admissible_rectifiable_deformation_chain_laws
  R h2 n n p v hv (g i) (g i.+1) hfLiftRectifiableStep hgLiftRectifiableStep
  T hT hRT hZeroV hJV.
split; first exact hLim.
have hTube := @deformation_tube_compact R n (car CC) (2 * n%:R)
  (smooth_compact_is_compact CC).
have hS := @deformation_limit_support R h2 n p.+1 _ _ _ hTube hLim
  (fun r hr => (nu_deformation_lift_raw_step_supported hT hTK hr).2).
apply: (rectifiable_current_interior_index hR) => x hx.
exact (@hL x (@hS x hx)).
Qed.
End NuDeformationLiftRectifiableStep.
