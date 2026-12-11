(** Federer (1969), 4.2.26, p. 431. Weighted control
    of the corrections after ordinary cubical deformation. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentIntegrationCriterion CurrentMassBasic CurrentVariationSubadditive
  IntegralCurrentClassesUP IntegralCurrentInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  CubicalRetraction CubicalRetractionSymmetry EuclideanClosedSupportTube
  AdmissibleDeformationUP DeformationTheoremAdmissible DeformationTheoremWeight
  DeformationTheoremDecomposition DeformationTheoremMass
  FlatChainsModNuSize FlatChainsModNuMassApprox
  NuDeformationOrdinaryParts NuDeformationUnitImages NuDeformationUnitErrors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitAdjusted.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j nu : nat.
Hypothesis hj : (j < n)%N.
(** Source for [hnUnitAdjusted]: Federer 4.2.26, p. 431,
    positive input degree forces positive ambient dimension. *)
Let hnUnitAdjusted : (0 < n)%N := leq_trans (ltn0Sn j) hj.
(** Source for [hJ]: Federer 4.2.26, p. 431,
    the boundary degree is at most the ambient dimension. *)
Let hJ : (j <= n)%N := ltnW hj.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variables K L : smooth_compact_set hNX Full.
Hypothesis hL : forall x,
  @euclidean_closed_support_tube R n (smooth_compact_carrier K) (2 * n%:R) x ->
  norm_domain_interior NX (smooth_compact_carrier L) x.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation massBase p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation v p := (@deformation_weight R n p a).
Local Notation u p := (fun x : X => @cubical_retraction_weight R n p (x + a)).
Local Notation adm p := (@is_admissible_current R h2 n (v p) p).
Local Notation admDegree p := (@is_admissible_degree_current R h2 n (u p) p).
Local Notation push p := (@deformation_push R h2 n p p a p).
Local Notation step p := (@deformation_step R h2 n p p a p).
Local Notation chain p := (@deformation_chain R h2 n p a p).
Local Notation pOrd := (@deformation_skeleton_part R h2 n j a).
Local Notation qOrd := (@deformation_boundary_part R h2 n j a).
Local Notation sOrd := (@deformation_homotopy_part R h2 n m a).
Local Notation rectIn p J :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull J).
Local Notation IFIn p :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p L).
Local Notation Fnu p := (@nu_flat_size R h2 n Full hFull L nu p).
Variables Ref Corr : C m.
Variables Bound Err Mult : C j.
Local Notation T := (Ref - Corr).
Hypothesis eBd : bd j T = Bound + Err + Mult *+ nu.
Hypothesis hT : admDegree m T.
Hypothesis hB : admDegree j (bd j T).
Hypothesis hRef : adm m Ref.
Hypothesis hCorr : adm m Corr.
Hypothesis hBound : adm j Bound.
Hypothesis hErr : adm j Err.
Hypothesis hPair : adm j (Bound + Err).
Hypothesis hMult : adm j Mult.
Hypothesis hR_Corr : rectIn m K Corr.
Hypothesis hR_Err : rectIn j K Err.
Hypothesis hR_Mult : rectIn j K Mult.

(** Source for [nu_deformation_unit_corrected_errors]:
    the exact formulas of Federer 4.2.9, p. 407, give four
    errors between a corrected integral deformation and
    its two primary sequences. Only the small ordinary
    mass errors contribute to the flat size in 4.2.26,
    pp. 423–424 and 431. *)
Lemma nu_deformation_unit_corrected_errors :
  [ /\ (Fnu m ((push m Ref - step j Bound) - pOrd T) <=
      massBase m (push m Corr) + massBase m (step j Err))%E,
    (Fnu j (bd j (pOrd T) - push j Bound) <= massBase j (push j Err))%E,
    (Fnu m (chain j Bound - qOrd T) <= massBase m (chain j Err))%E &
    (Fnu m.+1 (chain m Ref - sOrd T) <= massBase m.+1 (chain m Corr))%E ].
Proof.
have [hPushC _ hChainC] :=
  @nu_deformation_unit_images_rectifiable R h2 n hnUnitAdjusted m m hj (leqnn
  m) hj
    a ha Corr hCorr K L hL hR_Corr.
have [hPushA hStepA hChainA] :=
  @nu_deformation_unit_images_rectifiable R h2 n hnUnitAdjusted j j hJ (leqnn
  j) hJ
    a ha Err hErr K L hL hR_Err.
have [hPushM hStepM hChainM] :=
  @nu_deformation_unit_images_rectifiable R h2 n hnUnitAdjusted j j hJ (leqnn
  j) hJ
    a ha Mult hMult K L hL hR_Mult.
have [eP ePB eQ eS] := @nu_deformation_adjusted_formulas R h2 n j nu
  hj a Ref Corr Bound Err Mult eBd hT hB hRef hCorr hBound hErr hPair hMult.
have hIF q (Z : C q) : rectIn q L Z -> IFIn q Z.
  exact: rectifiable_current_is_integral_flat_supported.
split.
- rewrite eP.
  have hErrP := @nu_deformation_error_subtract_multiple R h2 n Full hFull
    L nu m (push m Ref - step j Bound) (push m Corr + step j Err)
      (step j Mult) (rectifiable_current_add hPushC hStepA) (hIF _ _ hStepM).
  exact: le_trans hErrP (current_mass_subadditive _ _).
- rewrite ePB.
  exact: (@nu_deformation_error_add_multiple R h2 n Full hFull L nu j
    (push j Bound) (push j Err) (push j Mult) hPushA (hIF _ _ hPushM)).
- rewrite eQ -opprB nu_flat_size_opp.
  exact: (@nu_deformation_error_add_multiple R h2 n Full hFull L nu m
    (chain j Bound) (chain j Err) (chain j Mult) hChainA (hIF _ _ hChainM)).
rewrite eS opprB addrC subrK.
exact: (@nu_flat_size_le_rect_mass R h2 n Full hFull nu L m.+1
  (chain m Corr) hChainC).
Qed.
End NuDeformationUnitAdjusted.
