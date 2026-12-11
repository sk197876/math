(** Federer (1969), 4.2.20, p. 417, and (4.2.20)^nu,
    p. 432. A rectifiable point chain is already polyhedral,
    so the degree-zero diffeomorphism is the identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  IntegralCurrentClassesUP IntegralCurrentAlgebra RectifiableZeroPolyhedral
  CurrentSupportExtensionality
  FlatChainsModNuCongruence FlatChainsModNuPolyhedral FlatChainsModNuNormalMass
  NuDeformationStatement NuDeformationClasses NuDeformationClassesAlgebra
  NuDeformationMassZero
  CurrentFlatIdentityPushforward EuclideanClosedSupportTube
  PolyhedralStraighteningZero NuApproximationStatement NuStraighteningStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationZero.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation InClass m := (@nu_deformation_in_class R h2 n nu m).
Local Notation PolyMod m :=
  (InClass m (@nu_polyhedral_classes R h2 n Full hFull nu m)).
Local Notation IntMod m :=
  (InClass m (@nu_integral_classes R h2 n Full hFull nu m)).
Local Notation RectMod m :=
  (InClass m (@nu_rect_classes R h2 n Full hFull nu m)).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation sup m := (@nu_support R h2 n Full hFull nu m).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [nu_approximation_zero_polyhedral]: Federer
    4.2.20, p. 417, in degree zero, with the original
    modular integral class on p. 426. *)
Lemma nu_approximation_zero_polyhedral (T : C 0%N) :
  IntMod 0%N T -> PolyMod 0%N T.
Proof.
change (RectMod 0%N T -> PolyMod 0%N T).
move/nu_deformation_rect_class_lift => [hT [P [hR hEq]]].
apply/nu_deformation_poly_class_lift; split=> //.
exists P; split=> //.
exact: (rectifiable_zero_polyhedral_union_iff P).1 hR.
Qed.

(** Source for [nu_approximation_identity_geometry]: the
    identity map used in the degree-zero approximation,
    Federer 4.2.20, p. 417. *)
Lemma nu_approximation_identity_geometry (A : set X) d :
  0 <= d -> @nu_approximation_near_identity R n A d id id.
Proof.
move=> hd; constructor.
- exact: polyhedral_straightening_identity_diffeomorphism.
- move=> x y.
  exact: (@polyhedral_straightening_identity_lipschitz R n d x y hd).
- move=> x y.
  exact: (@polyhedral_straightening_identity_lipschitz R n d x y hd).
- by move=> x; rewrite subrr (real_seminorm_zero hNX.1).
by [].
Qed.

(** Source for [nu_approximation_zero]: the degree-zero
    case of (4.2.20)^nu, Federer 4.2.26, p. 432. *)
Lemma nu_approximation_zero (T : C 0%N) d :
  IntMod 0%N T -> 0 < d ->
  @nu_approximation_conclusions R h2 n nu 0%N d T T id id.
Proof.
move=> hT hd; constructor.
- exact: nu_approximation_zero_polyhedral hT.
- exact: euclidean_closed_support_tube_includes (ltW hd).
- exact: nu_approximation_identity_geometry (ltW hd).
move=> hI hF; rewrite current_flat_lipschitz_identity_pushforward subrr /=.
by rewrite nu_deformation_zero_mass lee_fin ltW.
Qed.

(** Source for [nu_straightening_zero]: the degree-zero
    straightening for the first step of 4.2.20, p. 417. *)
Lemma nu_straightening_zero (T : C 0%N) d :
  IntMod 0%N T -> 0 < d ->
  @nu_straightening_conclusions R h2 n nu 0%N d T T 0 id id.
Proof.
move=> hT hd.
have hZero : @is_integral_current R h2 n Full hFull 1%N 0.
  exists (@smooth_compact_empty R X NX hNX Full).
  exact: integral_current_zero_supported.
constructor.
- exact: nu_approximation_zero_polyhedral hT.
- exact: nu_deformation_integral_class_of_integral hZero.
- move=> hI hF.
  rewrite current_flat_lipschitz_identity_pushforward raddf0 addr0.
  exact: nu_deformation_congruent_refl.
- by rewrite /nu_normal_mass /= raddf0 !nu_deformation_zero_mass adde0 lte_fin.
- move=> x [hx|hx].
  + exact: (@euclidean_closed_support_tube_includes R n (sup 0%N T) d
      (ltW hd) x hx).
  have hZeroF := nu_deformation_in_class_flat
    (@nu_deformation_integral_class_of_integral R h2 n nu 1%N 0 hZero).
  have hc := @federer_4_2_26_support_subset R h2 n Full hFull nu 1%N
    0 hZeroF x hx.
  apply: False_ind.
  exact: (@current_empty_support_iff_zero R h2 n 1%N Full hFull 0).2 erefl x hc.
exact: nu_approximation_identity_geometry (ltW hd).
Qed.
End NuApproximationZero.
