(** Federer (1969), 4.2.9, p. 406, and 4.2.26, p. 431.
    The actual dilation preserves the integral and polyhedral
    class implications and carries the modular support bounds
    to the new mesh. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentDilation
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion FlatChainsModNuCongruence FlatChainsModNuPolyhedral
  DeformationTheoremDilation DeformationTheoremStatement CubicalSkeleton
  EuclideanClosedSupportTube NuDeformationStatement NuDeformationClasses
  NuDeformationRescaleDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationRescaleGeometry.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation IF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Rect d := (@is_rectifiable_current R h2 n Full hFull d).
Local Notation sptNu d := (@nu_support R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation subClass d := (@nu_deformation_in_class R h2 n nu d).
Local Notation rectMod d :=
  (subClass d (@nu_rect_classes R h2 n Full hFull nu d)).
Local Notation integralMod d :=
  (subClass d (@nu_integral_classes R h2 n Full hFull nu d)).
Local Notation polyMod d :=
  (subClass d (@nu_polyhedral_classes R h2 n Full hFull nu d)).
Local Notation grid e d := (@deformation_dilated_skeleton R n e d).
Section DilationSupport.
Variable e : R.
Hypothesis he : 0 < e.
Local Notation Dil d T := (@current_dilation R h2 n d e he T).

(** Source for [nu_deformation_dilation_support]:
    combine the intersection definition of spt^nu on p. 425
    with the support bound on each congruent representative,
    as in Federer 4.2.9(4), p. 406, and 4.2.26, p. 431. *)
Lemma nu_deformation_dilation_support d (T : C d) :
  sptNu d (Dil d T) `<=` [set e *: x | x in sptNu d T].
Proof.
move=> y hy; exists (e^-1 *: y).
  move=> S hS hC.
  have hImage := hy (Dil d S) (nu_deformation_dilation_integral_flat he hS)
    (nu_deformation_dilation_congruent he hC).
  have [x hx eX] := deformation_dilation_support hImage.
  by rewrite -eX scalerA mulVf ?scale1r // lt0r_neq0.
by rewrite scalerA mulfV ?scale1r // lt0r_neq0.
Qed.

End DilationSupport.

Variable e : R.
Hypothesis he : 0 < e.
Local Notation Dil d T := (@current_dilation R h2 n d e he T).

(** Source for [nu_deformation_dilation_tube]:
    transport the modular supports in Federer 4.2.26, p. 431,
    by the dilation argument for 4.2.9(4), p. 406. *)
Lemma nu_deformation_dilation_tube (he' : 0 < e^-1)
    p q (A : C p) (B : C q) r :
  sptNu q B `<=` tube (sptNu p (current_dilation he' A)) r ->
  sptNu q (Dil q B) `<=` tube (sptNu p A) (r * e).
Proof.
move=> hBA y /(nu_deformation_dilation_support (T := B)) [x hx <-].
apply: (deformation_dilation_tube he
  (@nu_deformation_dilation_support e^-1 he' p A)).
by exists x=> //; exact: hBA.
Qed.

(** Source for [nu_deformation_dilation_rectifiable_class]:
    dilate a rectifiable representative of the class of
    Federer 4.2.26, p. 426. This preserves the hypotheses
    of (6)^nu and (7)^nu when changing scale on p. 431. *)
Lemma nu_deformation_dilation_rectifiable_class d (T : C d) :
  rectMod d T -> rectMod d (Dil d T).
Proof.
move/nu_deformation_rect_class_lift=> [hT [S [hS hTS]]].
apply/nu_deformation_rect_class_lift; split.
  exact: (nu_deformation_dilation_integral_flat he hT).
exists (Dil d S); split; first exact: (deformation_dilation_rectifiable he hS).
exact: (nu_deformation_dilation_congruent he hTS).
Qed.

(** Source for [nu_deformation_dilation_integral_class]:
    transport the rectifiable class and its boundary class
    in the definition of I^nu on p. 426, to use (6)^nu
    and (7)^nu at a different scale on p. 431. *)
Lemma nu_deformation_dilation_integral_class d (T : C d) :
  integralMod d T -> integralMod d (Dil d T).
Proof.
case: d T => [|j] T; first exact: nu_deformation_dilation_rectifiable_class.
rewrite !nu_deformation_integral_class_positive
  (deformation_dilation_boundary he).
by move=> [hT hB]; split; exact: nu_deformation_dilation_rectifiable_class.
Qed.

(** Source for [nu_deformation_dilation_polyhedral_class]:
    dilate the actual integral polyhedral representative in
    Federer 4.2.26, p. 426. Affine images of integral polyhedral
    currents preserve the class needed for (8)^nu and (9)^nu
    on p. 431 when changing scale. *)
Lemma nu_deformation_dilation_polyhedral_class d (T : C d) :
  polyMod d T -> polyMod d (Dil d T).
Proof.
move/nu_deformation_poly_class_lift=> [hT [S [hS hTS]]].
apply/nu_deformation_poly_class_lift; split.
  exact: (nu_deformation_dilation_integral_flat he hT).
exists (Dil d S); split.
  exact: (deformation_dilation_integral_polyhedral he hS).
exact: (nu_deformation_dilation_congruent he hTS).
Qed.

(** Source for [nu_deformation_unit_skeleton]:
    the mesh in Federer 4.2.9 is 2 eps, and the unit-scale
    cubical skeleton of pp. 406–407 has mesh 2. *)
Lemma nu_deformation_unit_skeleton d : grid 1 d = cubical_skeleton n d.
Proof.
apply/seteqP; split=> [x [y hy <-]|x hx]; first by rewrite scale1r.
by exists x=> //; rewrite scale1r.
Qed.
End NuDeformationRescaleGeometry.
