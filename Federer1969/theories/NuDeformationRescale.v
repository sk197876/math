(** Federer (1969), 4.2.9, p. 406, and 4.2.26, p. 431.
    The unit-scale deformation modulo nu implies the same
    conclusions at every positive mesh size. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentDilation
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion FlatChainsModNuCongruence FlatChainsModNuMass
  FlatChainsModNuNormalMass DeformationTheoremDilation
  NuDeformationStatement NuDeformationRescaleDilation
  NuDeformationRescaleGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationRescale.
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
Local Notation Nnu d := (@nu_normal_mass R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation Pos j := (@nu_deformation_positive_conclusions R h2 n nu j).
Local Notation Zero := (@nu_deformation_zero_conclusions R h2 n nu).

(** Source for [nu_deformation_positive_rescale]:
    "the general theorem is easily reduced to the special case
    eps = 1 by means of the map mu_eps", Federer 4.2.9,
    p. 406, applied to all positive-degree conclusions of
    (4.2.9)^nu as stated in 4.2.26, p. 431. *)
Lemma nu_deformation_positive_rescale j :
  (forall T : C j.+1, IF j.+1 T -> (Nnu j.+1 T < +oo)%E ->
    exists (P Q : C j.+1) (S : C j.+2), Pos j 1 T P Q S) ->
  forall (T : C j.+1) (e : R), IF j.+1 T -> (Nnu j.+1 T < +oo)%E ->
    0 < e -> exists (P Q : C j.+1) (S : C j.+2), Pos j e T P Q S.
Proof.
move=> hUnit T e hT hN he.
have he' : 0 < e^-1 by rewrite invr_gt0.
pose T' := current_dilation he' T.
have hTF := nu_deformation_dilation_integral_flat he' hT.
have hNF := nu_deformation_dilation_normal_mass_finite he' hT hN.
have [P [Q [S [hParts hMass hSupport hSkeleton hInt
    hRectB hPolyB hPoly]]]] := hUnit T' hTF hNF.
have [hP hQ hS hDec] := hParts.
have hPI := integral_polyhedral_current_is_integral hP.
have hPF := rectifiable_current_is_integral_flat
  (integral_current_is_rectifiable hPI).
have hBT := nu_global_boundary_integral_flat hT.
have hBP := nu_global_boundary_integral_flat hPF.
have eT := @nu_deformation_dilation_mass_inverse R h2 n nu e he' j.+1 T hT.
have eBT := @nu_deformation_dilation_mass_inverse R h2 n nu e he'
  j (Bd j T) hBT.
have eP := @nu_deformation_dilation_mass_scaled R h2 n nu e he j.+1 P hPF.
have eBP := @nu_deformation_dilation_mass_scaled R h2 n nu e he
  j (Bd j P) hBP.
have eQ := @nu_deformation_dilation_mass_scaled R h2 n nu e he j.+1 Q hQ.
have eS := @nu_deformation_dilation_mass_scaled R h2 n nu e he j.+2 S hS.
have eBd := deformation_dilation_boundary he' T.
exists (current_dilation he P), (current_dilation he Q),
  (current_dilation he S).
constructor.
- split.
  + exact: (deformation_dilation_integral_polyhedral he hP).
  + exact: (nu_deformation_dilation_integral_flat he hQ).
  + exact: (nu_deformation_dilation_integral_flat he hS).
  have hC := nu_deformation_dilation_congruent he hDec.
  rewrite /T' (deformation_dilation_cancel he he')
    !deformation_dilation_add -deformation_dilation_boundary in hC.
  exact hC.
- move: hMass; rewrite !expr1n invr1 !mule1.
  rewrite /T' eBd eT eBT.
  by rewrite (deformation_dilation_boundary he) eP eBP eQ eS.
- have [hPS hPQ] := hSupport.
  rewrite mulr1 /T' in hPS hPQ.
  rewrite eBd in hPQ.
  rewrite (deformation_dilation_boundary he); split.
  + move=> y [hy|hy].
    * apply: (@nu_deformation_dilation_tube R h2 n nu e he he'
        j.+1 j.+1 T P (2 * n%:R) _ y hy).
      by move=> x hx; apply: hPS; left.
    * apply: (@nu_deformation_dilation_tube R h2 n nu e he he'
        j.+1 j.+2 T S (2 * n%:R) _ y hy).
      by move=> x hx; apply: hPS; right.
  + move=> y [hy|hy].
    * apply: (@nu_deformation_dilation_tube R h2 n nu e he he'
        j j (Bd j T) (Bd j P) (2 * n%:R) _ y hy).
      by move=> x hx; apply: hPQ; left.
    * apply: (@nu_deformation_dilation_tube R h2 n nu e he he'
        j j.+1 (Bd j T) Q (2 * n%:R) _ y hy).
      by move=> x hx; apply: hPQ; right.
- move: hSkeleton=> [hTop hLower].
  rewrite nu_deformation_unit_skeleton in hTop.
  rewrite nu_deformation_unit_skeleton in hLower.
  rewrite (deformation_dilation_boundary he); split.
  + exact: (@deformation_dilation_skeleton R h2 n e he j.+1 j.+1 P hTop).
  + exact: (@deformation_dilation_skeleton R h2 n e he j j
      (Bd j P) hLower).
- move=> hI.
  have [hQI hSI] := hInt (nu_deformation_dilation_integral_class he' hI).
  split; [exact: (nu_deformation_dilation_integral_class he hQI)|].
  exact: (nu_deformation_dilation_integral_class he hSI).
- move=> hR; apply: (nu_deformation_dilation_integral_class he); apply: hRectB.
  rewrite /T' eBd.
  exact: (nu_deformation_dilation_rectifiable_class he' hR).
- move=> hB.
  apply: (nu_deformation_dilation_polyhedral_class he); apply: hPolyB.
  rewrite /T' eBd.
  exact: (nu_deformation_dilation_polyhedral_class he' hB).
- move=> hB; apply: (nu_deformation_dilation_polyhedral_class he); apply: hPoly.
  exact: (nu_deformation_dilation_polyhedral_class he' hB).
Qed.

(** Source for [nu_deformation_zero_rescale]:
    the degree-zero estimates in Federer 4.2.9(3)–(5),
    p. 406, retained in (4.2.9)^nu, p. 431, and the two
    class implications for the homotopy current. *)
Lemma nu_deformation_zero_rescale :
  (forall T : C 0%N, IF 0%N T -> (Nnu 0%N T < +oo)%E ->
    exists (P : C 0%N) (S : C 1%N), Zero 1 T P S) ->
  forall (T : C 0%N) (e : R), IF 0%N T -> (Nnu 0%N T < +oo)%E ->
    0 < e -> exists (P : C 0%N) (S : C 1%N), Zero e T P S.
Proof.
move=> hUnit T e hT hN he.
have he' : 0 < e^-1 by rewrite invr_gt0.
pose T' := current_dilation he' T.
have hTF := nu_deformation_dilation_integral_flat he' hT.
have hNF := nu_deformation_dilation_normal_mass_finite he' hT hN.
have [P [S [hParts hMass hSupport hSkeleton hInt hPoly]]] := hUnit T' hTF hNF.
have [hP hS hDec] := hParts.
have hPI := integral_polyhedral_current_is_integral hP.
have hPF := rectifiable_current_is_integral_flat
  (integral_current_is_rectifiable hPI).
have eT := @nu_deformation_dilation_mass R h2 n nu e^-1 he' 0%N T hT.
have eP := @nu_deformation_dilation_mass R h2 n nu e he 0%N P hPF.
have eS := @nu_deformation_dilation_mass_scaled R h2 n nu e he 1%N S hS.
rewrite expr0 mul1e in eT.
rewrite expr0 mul1e in eP.
rewrite expr1 in eS.
exists (current_dilation he P), (current_dilation he S); constructor.
- split.
  + exact: (deformation_dilation_integral_polyhedral he hP).
  + exact: (nu_deformation_dilation_integral_flat he hS).
  have hC := nu_deformation_dilation_congruent he hDec.
  rewrite /T' (deformation_dilation_cancel he he')
    deformation_dilation_add -deformation_dilation_boundary in hC.
  exact hC.
- have [hMP hMS] := hMass.
  rewrite /T' eT in hMP.
  rewrite /T' invr1 mule1 eT in hMS.
  rewrite eP eS.
  split; [exact hMP|exact hMS].
- rewrite mulr1 /T' in hSupport.
  move=> y [hy|hy].
  + apply: (@nu_deformation_dilation_tube R h2 n nu e he he'
      0%N 0%N T P (2 * n%:R) _ y hy).
    by move=> x hx; apply: hSupport; left.
  + apply: (@nu_deformation_dilation_tube R h2 n nu e he he'
      0%N 1%N T S (2 * n%:R) _ y hy).
    by move=> x hx; apply: hSupport; right.
- rewrite nu_deformation_unit_skeleton in hSkeleton.
  exact: (@deformation_dilation_skeleton R h2 n e he 0%N 0%N P hSkeleton).
- move=> hI; apply: (nu_deformation_dilation_integral_class he); apply: hInt.
  exact: (nu_deformation_dilation_integral_class he' hI).
- move=> hP0.
  apply: (nu_deformation_dilation_polyhedral_class he); apply: hPoly.
  exact: (nu_deformation_dilation_polyhedral_class he' hP0).
Qed.

(** Source for [nu_deformation_unit_scale]:
    the eps = 1 instance of the conclusions of (4.2.9)^nu,
    Federer 4.2.26, p. 431, by the reduction in 4.2.9, p. 406. *)
Definition nu_deformation_unit_scale m : Prop :=
  match m with
  | 0%N => forall (T : C 0%N), IF 0%N T -> (Nnu 0%N T < +oo)%E ->
      exists (P : C 0%N) (S : C 1%N), Zero 1 T P S
  | j.+1 => forall (T : C j.+1), IF j.+1 T -> (Nnu j.+1 T < +oo)%E ->
      exists (P Q : C j.+1) (S : C j.+2), Pos j 1 T P Q S
  end.

(** Source for [nu_deformation_theorem_from_unit_scale]:
    the unit-mesh case suffices for the actual modulo-nu
    deformation theorem (4.2.9)^nu in Federer 4.2.26, p. 431. *)
Theorem nu_deformation_theorem_from_unit_scale m :
  ((0 < nu)%N -> nu_deformation_unit_scale m) ->
  @nu_deformation_theorem_statement R h2 n nu m.
Proof.
move=> hUnit hNu.
have h := hUnit hNu.
clear hUnit.
case: m h => [|j] h /=.
  exact: nu_deformation_zero_rescale h.
exact: nu_deformation_positive_rescale h.
Qed.
End NuDeformationRescale.
