(** Federer (1969), 4.2.26, p. 431, (4.2.14)^nu. The rectifiable
    part is already covered by the representative theory on p. 430
    and the ordinary null-variation theorem 4.2.14, pp. 410–411.
    The erratum at p. 431 line 28 restores the script projection
    measure symbol used on p. 410. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentMassSealed
  CurrentFiniteMassRepresentation IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions RectifiableCurrentBasic
  FlatChainsModNuCongruence FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuMassApprox
  FlatChainsModNuSplit IntegralGeometricMeasure IntegralGeometricNullVariation
  NormalTopCoefficient NuRepresentativeDefinition NuRepresentativeDecomposition
  NuRepresentativeMass NuRepresentativeVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricRectifiable.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation modVariation := (@nu_variation R h2 n Full hFull nu m).

(** Source for [nu_deformation_integral_geometric_rectifiable_null]:
    the rectifiable case of Federer (4.2.14)^nu, p. 431. Use the actual
    representative of p. 430 and equality of its two variations.
    The corrected integral-geometric measure is the one of 2.10.5. *)
Lemma nu_deformation_integral_geometric_rectifiable_null (T : C)
    (hmn : (m <= n)%N) (E : set X) :
  (0 < nu)%N -> (0 < m)%N -> rect T ->
  @integral_geometric_measure R n m hmn 1%E E = 0%E ->
  modVariation T [set x : UT | E (set_val x)] = 0%E.
Proof.
move=> hNu hm hTR hE.
have [P [Q [hRep [hQR eT]]]] :=
  @federer_4_2_26_representative_decomposition R h2 n m Full hFull nu hNu
    T hTR.
have hTRI := rectifiable_current_is_integral_flat hTR.
have hPRI := rectifiable_current_is_integral_flat hRep.1.
have [L hL] := rectifiable_current_is_integral_flat hQR.
have hCong : @nu_congruent R h2 n Full hFull nu m T P.
  exists L; rewrite eT scaler_nat [P + _]addrC addrK.
  exact: (@nu_flat_size_multiple R h2 n Full hFull L nu m Q hL).
have [K hK] := hTR.
have hTNuFinite := le_lt_trans (nu_mass_le_rect_mass nu hK)
  (rectifiable_current_finite_mass hK).
have [hFlat hFinite] := rectifiable_current_is_flat_finite_mass hRep.1.
pose hP := @current_finite_mass_representation R h2 n m Full hFull P hFinite.
have hMassGeneric (hU : forall x, Full x -> norm_domain_interior NX Full x) :
    forall S : @current_space R h2 n Full hU m,
      @nu_representative R h2 n Full hU nu m S ->
      @nu_mass R h2 n Full hU nu m S =
      @CurrentMass.value R h2 n m Full hU S.
  have -> : hU = @normal_top_base_interior R n := Prop_irrelevance _ _.
  move=> S hS.
  exact: (@federer_4_2_26_representative_mass R h2 n m nu S hNu hS).
have eP := hMassGeneric hFull P hRep.
rewrite (@nu_variation_congruence R h2 n Full hFull nu m
  T P hTRI hPRI hTNuFinite hCong).
rewrite (@federer_4_2_26_representative_variation_eq R h2 n
  Full hFull nu m P hP hRep.1 eP).
exact: (@federer_4_2_14 R h2 n m hmn P hFinite E hm hFlat hE).
Qed.
End NuGeometricRectifiable.
