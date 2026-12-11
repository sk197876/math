(** Federer (1969), 4.2.5, p. 402, and 4.2.26, pp. 431–432.
    Cubical terms supported in a common compact have finitely
    many coefficient classes at each fixed positive mesh. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet SmoothCompactNeighbourhoods
  CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentDilation CurrentLipschitzCompactImage
  IntegralCurrentClassesUP FlatChainsModNuCongruence
  CubicalSkeleton DeformationTheoremDilation DeformationTheoremStatement
  NuDeformationCubicalFiniteGrid NuDeformationCubicalFiniteLimit
  NuDeformationRescaleDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessCubicalCodes.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation Intg m := (@is_integral_current R h2 n Full hFull m).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation Bd m := (@current_boundary R h2 n m Full hFull).
Local Notation grid e m := (@deformation_dilated_skeleton R n e m).
Variable nu : nat.
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).

(** Source for [nu_compactness_cubical_boundary_support]:
    the actual boundary support condition in 4.2.9(5), p. 406,
    for the cubical terms of Federer 4.2.26, pp. 431–432.
    The boundary is vacuous in degree zero. *)
Definition nu_compactness_cubical_boundary_support e m : C m -> Prop :=
  match m as k return C k -> Prop with
  | 0%N => fun _ => True
  | j.+1 => fun P => spt j (Bd j P) `<=` grid e j
  end.

(** Source for [dilation_integral]: the dilation reduction in
    Federer 4.2.9, p. 406, preserves integral currents. This
    supporting lemma combines the degree-zero and positive forms. *)
Local Lemma dilation_integral d (hd : 0 < d) m (P : C m) :
  Intg m P -> Intg m (current_dilation hd P).
Proof.
case: m P => [|j] P.
  exact: (@deformation_dilation_integral_zero R h2 n d hd P).
exact: (@deformation_dilation_integral R h2 n d hd j P).
Qed.

(** Source for [inverse_dilated_grid]: the mesh reduction in
    Federer 4.2.9, p. 406, sends the geometric skeleton in (5)
    back to the unit skeleton. This is the support comparison. *)
Local Lemma inverse_dilated_grid e (he : 0 < e) (hi : 0 < e^-1)
    m k (P : C m) :
  spt m P `<=` grid e k ->
  spt m (current_dilation hi P) `<=` cubical_skeleton n k.
Proof.
move=> hP y /deformation_dilation_support [x hx <-].
have [z hz <-] := hP x hx.
by rewrite scalerA mulVf ?scale1r // lt0r_neq0.
Qed.

(** Source for [inverse_dilated_boundary]: the lower-skeleton
    condition of Federer 4.2.9(5), p. 406, also transforms
    by inverse dilation. The assertion is vacuous in degree zero. *)
Local Lemma inverse_dilated_boundary e (he : 0 < e) (hi : 0 < e^-1)
    m (P : C m) :
  nu_compactness_cubical_boundary_support e P ->
  @nu_deformation_cubical_boundary_support R h2 n m
    (current_dilation hi P).
Proof.
case: m P => [|j] P //= hP.
rewrite (deformation_dilation_boundary hi).
exact: (@inverse_dilated_grid e he hi j j (Bd j P) hP).
Qed.

(** Source for [nu_compactness_dilated_cubical_codes]:
    inverse dilation changes the common compact and the mesh,
    and equal unit-grid codes give congruence by the coefficient
    calculation of Federer 4.2.26, pp. 430–431. The finite
    family supplies the compactness argument on p. 432. *)
Lemma nu_compactness_dilated_cubical_codes e (D : Index) m
    (P : nat -> C m) :
  (0 < nu)%N -> 0 < e ->
  (forall i, Intg m (P i)) ->
  (forall i, spt m (P i) `<=` car D) ->
  (forall i, spt m (P i) `<=` grid e m) ->
  (forall i, nu_compactness_cubical_boundary_support e (P i)) ->
  exists I : finType, exists f : nat -> I,
    forall i j, f i = f j -> Cong m (P i) (P j).
Proof.
move=> hNu he hI hD hG hB.
have hi : 0 < e^-1 by rewrite invr_gt0.
pose P' i := current_dilation hi (P i).
pose hImage := @current_dilation_image R n e^-1.
pose hLocal := @deformation_dilation_local R n e^-1.
pose D' := @current_lipschitz_compact_image R n n Full Full
  hFull (current_dilation_map e^-1) hImage hLocal D.
have [J hDJ] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull D'.
have hI' i : Intg m (P' i) := dilation_integral hi (hI i).
have hD' i : spt m (P' i) `<=` car D'.
  rewrite current_lipschitz_compact_image_carrier.
  move=> y /deformation_dilation_support [x hx <-].
  by exists x; [exact: hD i x hx | rewrite current_dilation_mapE].
have hG' i : spt m (P' i) `<=` cubical_skeleton n m.
  exact: (@inverse_dilated_grid e he hi m m (P i) (hG i)).
have hB' i : @nu_deformation_cubical_boundary_support R h2 n m (P' i).
  exact: (@inverse_dilated_boundary e he hi m (P i) (hB i)).
have [I [f hf]] := @nu_deformation_cubical_finite_codes R h2 n m nu
  D' J hDJ P' hNu hI' hD' hG' hB'.
exists I, f => i j eij.
have hC : Cong m (P' i) (P' j) by exists J; exact: hf i j eij.
have h := nu_deformation_dilation_congruent he hC.
by rewrite /P' !(deformation_dilation_cancel he hi) in h.
Qed.
End NuCompactnessCubicalCodes.
