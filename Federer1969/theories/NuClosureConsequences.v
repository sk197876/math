(** Federer (1969), 4.2.26, p. 432. The global finite
    modular normal-mass characterization and the balanced
    representative of every finite-mass class. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentOpenAmbientVariationSealed
  CurrentIntegrationCriterion IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentBasic FlatChainsModNuCongruence
  FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuNormalMass
  FlatChainsModNuRepresentative
  FlatChainsModNuSplit IntegralCurrentUnionInclusions
  NuRepresentativeDefinition NuRepresentativeMass NuRepresentativeVariation
  NuDeformationStatement NuDeformationClasses NuDeformationTranslationVariation
  NuClosureGlobal NuClosureRepresentativeIndex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureConsequences.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Hypothesis hNu : (0 < nu)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation InClass m := (@nu_deformation_in_class R h2 n nu m).
Local Notation RectMod m := (InClass m (@nu_rect_classes R h2 n Full hFull nu
  m)).
Local Notation IntMod m := (InClass m (@nu_integral_classes R h2 n Full hFull
  nu m)).
Local Notation Balanced m := (@nu_representative R h2 n Full hFull nu m).

(** Source for [nu_closure_rectifiable_class_mass]: the
    global consequence of (4.2.16)^nu on p. 432, for one
    mass, using (4.2.26) pp. 426–427 in the reverse direction. *)
Lemma nu_closure_rectifiable_class_mass m (T : C m) :
  RectMod m T <-> IF m T /\ (Mnu m T < +oo)%E.
Proof.
rewrite nu_deformation_rect_class_lift; split.
- move=> [hF [S [[K hS] hTS]]]; split=> //.
  rewrite (federer_4_2_26_mass_congruence hTS).
  have hM := @nu_mass_le_rect_mass R h2 n Full hFull nu K m S hS.
  exact: le_lt_trans hM (rectifiable_current_finite_mass hS).
move=> [hF hMass]; split=> //.
exact: (@federer_4_2_26_finite_mass_rectifiable R h2 n nu hNu m T hF hMass).
Qed.

(** Source for [federer_4_2_26_integral_class_finite_normal_mass]:
    the global equality immediately following (4.2.20)^nu on
    p. 432, with p. 426's separate zero-degree convention. *)
Theorem federer_4_2_26_integral_class_finite_normal_mass m (T : C m) :
  IntMod m T <-> IF m T /\ (Nnu m T < +oo)%E.
Proof.
case: m T => [|j] T; first exact: nu_closure_rectifiable_class_mass.
rewrite nu_deformation_integral_class_positive
  !nu_closure_rectifiable_class_mass.
split.
- move=> [[hT hMT] [_ hMB]]; split=> //.
  exact: lte_add_pinfty hMT hMB.
move=> [hT hN].
change (is_true ((Mnu j.+1 T + Mnu j (bd j T)) < +oo)%E) in hN.
have hMT := le_lt_trans (leeDl _ (@nu_mass_ge0 R h2 n Full hFull nu j (bd j
  T))) hN.
have hMB := le_lt_trans (leeDr _ (@nu_mass_ge0 R h2 n Full hFull nu j.+1 T)) hN.
split; first exact: conj hT hMT.
exact: conj (nu_global_boundary_integral_flat hT) hMB.
Qed.

(** Source for [federer_4_2_26_finite_mass_representative]:
    the balanced literal representative of a finite-mass
    integral-flat class, Federer 4.2.26, p. 432. Its ordinary
    variation is the modular variation of the original class. *)
Theorem federer_4_2_26_finite_mass_representative m (T : C m) :
  IF m T -> (Mnu m T < +oo)%E ->
  exists S : C m, Balanced m S /\ Cong m T S /\
    Mnu m T = @CurrentMass.value R h2 n m Full hFull S /\
    @current_support R h2 n Full hFull m S `<=`
      @nu_support R h2 n Full hFull nu m T.
Proof.
move=> hT hMT.
have [Y [hY hTY]] := @federer_4_2_26_finite_mass_rectifiable R h2 n nu hNu m
  T hT hMT.
have [S [hS hYS]] := @nu_closure_balance_congruent R h2 n nu m Y hNu hY.
have hTS := nu_congruent_trans hTY hYS.
exists S; split=> //; split=> //.
split.
  rewrite (federer_4_2_26_mass_congruence hTS).
  exact: (@nu_closure_full_representative_mass R h2 n nu m hFull S hNu hS).
exact: (@nu_closure_balanced_support_subset R h2 n nu m T S hNu hT hMT hS hTS).
Qed.
(** Source for [federer_4_2_26_finite_mass_representative_variation]:
    p. 432, the modular variation is precisely the ordinary variation
    of the actual balanced representative. *)
Corollary federer_4_2_26_finite_mass_representative_variation m (T : C m) :
  IF m T -> (Mnu m T < +oo)%E ->
  exists (S : C m) (hS : @is_integration_representable_current R h2 n m Full
  hFull S),
    Balanced m S /\ Cong m T S /\
    @nu_deformation_variation R h2 n nu m T =
      @CurrentOpenAmbientVariation.value R h2 n m Full hFull S hS.
Proof.
move=> hT hMT.
have [S [hS [hTS [eM _]]]] := federer_4_2_26_finite_mass_representative hT hMT.
have [hRect [hSRep _]] := hS.
have hSF := rectifiable_current_is_integral_flat hRect.
have hE := @nu_variation_congruence R h2 n Full hFull nu m T S hT hSF hMT hTS.
have eS : Mnu m S = @CurrentMass.value R h2 n m Full hFull S.
  by rewrite -(federer_4_2_26_mass_congruence hTS).
exists S, hSRep; split=> //; split=> //.
rewrite /nu_deformation_variation hE.
exact: (@federer_4_2_26_representative_ambient_variation_eq
  R h2 n Full hFull nu m S hSRep hRect eS).
Qed.
End NuClosureConsequences.
