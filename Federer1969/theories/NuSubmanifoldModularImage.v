(** Federer (1969), 4.2.26, pp. 425, 430 and 432. A map that
    fixes the modular support of a rectifiable class fixes
    that class, including the zero-degree boundary case. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces FlatCurrentsUP LipschitzUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions CurrentFlatLipschitzPushforwardSealed
  FlatCompactnessRetraction FlatChainsModNuCongruence
  FlatChainsModNuRepresentative
  NuDeformationStatement NuDeformationClasses NuRepresentativeDefinition
  NuBoundaryChartPush NuClosureRepresentativeIndex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldModularImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation RectMod := (@nu_deformation_in_class R h2 n nu m
  (@nu_rect_classes R h2 n Full hFull nu m)).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu m).
Variable f : X -> X.
Hypothesis hf : @is_locally_metric_lipschitz R XT XT Full f.
Local Notation img := (fun (x : X) (_ : True) => (Logic.I : Full (f x))).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hf).

(** Source for [nu_submanifold_fixed_rectifiable_class]: apply the
    support identity for a balanced representative on pp. 425 and
    430 to the original boundary class in the extension on p. 432. *)
Lemma nu_submanifold_fixed_rectifiable_class (T : C) (hTF : Flat T) :
  (0 < nu)%N -> RectMod T ->
  (forall x, sptNu T x -> f x = x) -> Cong (Push T hTF) T.
Proof.
move=> hNu hRect hFix.
have [hTI [A [hA hTA]]] :=
  (@nu_deformation_rect_class_lift R h2 n nu m T).1 hRect.
have [S [hS hAS]] := @nu_closure_balance_congruent R h2 n nu m A hNu hA.
have hTS := nu_congruent_trans hTA hAS.
have hMT := @nu_deformation_rect_class_finite_mass R h2 n nu m T hRect.
have hSup := @nu_closure_balanced_support_subset R h2 n nu m
  T S hNu hTI hMT hS hTS.
have hSF := (rectifiable_current_is_flat_finite_mass hS.1).1.
have hSI := rectifiable_current_is_integral_flat hS.1.
have hFixed x (hx : spt S x) : f x = x := hFix x (hSup x hx).
have eS := @flat_compactness_push_fixed R h2 n f hf m S hSF hFixed.
rewrite (@flat_compactness_push_value R h2 n f hf m S hSF) in eS.
have hPush := @nu_boundary_chart_push_congruent R h2 n n nu f hf m
  T S hTF hSF hTI hSI hTS.
rewrite eS in hPush.
exact: nu_congruent_trans hPush (nu_congruent_sym hTS).
Qed.
End NuSubmanifoldModularImage.
