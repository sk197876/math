(** Federer (1969), 4.2.26, p. 431. The extreme ambient
    dimensions in the actual modular deformation theorem. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentAboveDimension
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentZeroAmbient
  PolyhedralCurrentUnion FlatChainsModNuCongruence FlatChainsModNuMass
  CubicalSkeleton EuclideanClosedSupportTube DeformationTheoremStatement
  DeformationTheorem NuDeformationStatement NuDeformationMassZero
  NuDeformationClassesAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationZeroCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable nu : nat.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation sptNu m := (@nu_support R h2 n Full hFull nu m).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Poly m := (@is_integral_polyhedral_current R h2 n m Full hFull).

(** Source for [nu_deformation_zero_integral_flat]: the
    integral-flat group of Federer 4.1.24, p. 381 has zero,
    also used in 4.2.26, p. 431. *)
Local Lemma nu_deformation_zero_integral_flat m : IF m 0.
Proof.
exists (smooth_compact_empty hNX Full).
exact: integral_flat_current_zero_supported.
Qed.

(** Source for [nu_deformation_zero_support]: the support of
    the zero modular class is empty by the support definition,
    Federer 4.2.26, p. 425. *)
Local Lemma nu_deformation_zero_support m x : ~ sptNu m 0 x.
Proof.
move=> hx; apply: (@deformation_zero_current_support R h2 n m x).
exact: (@federer_4_2_26_support_subset R h2 n Full hFull nu
  m 0 (nu_deformation_zero_integral_flat m) x hx).
Qed.

(** Source for [nu_deformation_above_dimension]: all currents
    of degrees m > n vanish by 4.1.10, p. 364, so use zero
    P, Q and S in the modular deformation, 4.2.26, p. 431. *)
Lemma nu_deformation_above_dimension j (e : R) (T : C j.+1) :
  (n < j.+1)%N -> @nu_deformation_positive_conclusions R h2 n nu j e T 0 0 0.
Proof.
move=> hj.
rewrite (@current_above_dimension R h2 n j.+1 hj Full hFull T).
have hPoly m : Poly m 0 by exact: integral_polyhedral_union_zero.
have hPMod m := @nu_deformation_poly_class_of_polyhedral R h2 n nu
  m 0 (hPoly m).
have hIMod m := @nu_deformation_poly_class_integral R h2 n nu
  m 0 (hPMod m).
constructor.
- split; [exact: hPoly|exact: nu_deformation_zero_integral_flat|
    exact: nu_deformation_zero_integral_flat|].
  by rewrite !linear0 !addr0; exact: nu_deformation_congruent_refl.
- by split; rewrite ?linear0 !nu_deformation_zero_mass !mul0e ?adde0 ?mule0.
- by split; rewrite ?linear0=> x [] /nu_deformation_zero_support.
- by split; rewrite ?linear0=> x /deformation_zero_current_support.
- by move=> _; split; exact: hIMod.
- by move=> _; exact: hIMod.
- by move=> _; exact: hPMod.
by move=> _; exact: hPMod.
Qed.
End NuDeformationZeroCurrent.

Section NuDeformationZeroAmbient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X := (R_n R 0%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable nu : nat.
Local Notation C m := (@current_space R h2 0%N Full hFull m).
Local Notation IF m := (@is_integral_flat_current R h2 0%N Full hFull m).
Local Notation Poly m := (@is_integral_polyhedral_current R h2 0%N m Full
  hFull).

(** Source for [nu_deformation_zero_ambient]: in ambient
    dimension zero the actual integral-flat zero-current
    is already integral polyhedral by 4.1.24, p. 381. Take
    P = T and S = 0, as in 4.2.9, p. 406, for the extension
    on p. 431. *)
Lemma nu_deformation_zero_ambient (e : R) (T : C 0%N) :
  IF 0%N T -> 0 < e -> @nu_deformation_zero_conclusions R h2 0%N nu e T T 0.
Proof.
move=> hT he.
have hPoly0 : Poly 1%N 0 by exact: integral_polyhedral_union_zero.
have hPM := @nu_deformation_poly_class_of_polyhedral R h2 0%N nu
  1%N 0 hPoly0.
have hW (x : X) : @cubical_skeleton R 0%N 0%N x.
  by rewrite federer_4_2_5_skeleton.
have hRad : 0 <= 2 * (0%N%:R : R) * e.
  by rewrite mulr0 mul0r.
constructor.
- split.
  + have [K hK] := hT.
    exists K; exact: (zero_ambient_integral_flat_polyhedral_iff K T).1 hK.
  + exact: nu_deformation_zero_integral_flat.
  by rewrite linear0 addr0; exact: nu_deformation_congruent_refl.
- split=> //.
  rewrite nu_deformation_zero_mass mul0e.
  apply: mule_ge0; last exact: nu_mass_ge0.
  by rewrite lee_fin; exact: deformation_gamma_ge0.
- move=> x [hx|/nu_deformation_zero_support //].
  exact: (euclidean_closed_support_tube_includes hRad).
- move=> x _; exists (e^-1 *: x); first exact: hW.
  by rewrite scalerA mulfV ?scale1r // gt_eqF.
- move=> _; exact: nu_deformation_poly_class_integral hPM.
by move=> _; exact hPM.
Qed.
End NuDeformationZeroAmbient.
