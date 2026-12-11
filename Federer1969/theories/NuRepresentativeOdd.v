(** Federer (1969), 4.2.26, p. 432. Distinct
    rectifiable representatives cannot be congruent
    modulo an odd positive integer. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal div topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet CurrentSpaces
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentMassZeroDetection
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentVariationSubadditive MeasurePushforward HausdorffMeasure
  IntegralCurrentClassesUP IntegralCurrentInclusions
  AdmissibleDeformationRectifiableRestriction IntegralCurrentUnionInclusions
  RectifiableCurrentNegate FlatChainsModNuCongruence FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuSlice FlatChainsModNuSliceLimit
  FlatChainsModNuRepresentative
  FlatChainsModNuVariationNegate NuDeformationMassZero
  NuRepresentativeDefinition NuRepresentativeDecomposition
  NuRepresentativeRounding
  NuRepresentativeOddBound NuRepresentativeVariationScale
  NuClosureRepresentativeIndex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeOdd.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Mn nu := (@nu_mass R h2 n Full hFull nu m).
Local Notation Cong nu := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Balanced nu := (@nu_representative R h2 n Full hFull nu m).
Local Notation H := (@hausdorff_measure R E m).
Local Notation Var S hS := (@CurrentOpenAmbientVariation.value R h2 n m Full
  hFull S hS).

(** Source for [nu_representative_one_zero]: the unit modulus
    in the odd-modulus assertion of Federer 4.2.26, p. 432. *)
Local Lemma nu_representative_one_zero (Q : C) : Balanced 1%N Q -> Q = 0.
Proof.
move=> hQ.
have [J hJ] := hQ.1.
have hEq : Cong 1%N Q 0.
  exists J; rewrite subr0 -[Q]mulr1n.
  exact: nu_flat_size_multiple
  (rectifiable_current_is_integral_flat_supported hJ).
apply: current_mass_zero_implies_zero.
rewrite -(@nu_closure_full_representative_mass R h2 n 1%N m hFull Q (ltn0Sn
  0) hQ).
rewrite (federer_4_2_26_mass_congruence hEq).
exact: nu_deformation_zero_mass.
Qed.

(** Source for [nu_representative_literal_multiple]: the balancing
    decomposition on p. 430 shows that a rectifiable null class is an
    actual multiple of a rectifiable current, as used on p. 432. *)
Local Lemma nu_representative_literal_multiple nu (D : C) :
  (0 < nu)%N -> Rect D -> Cong nu D 0 ->
  exists Q : C, Rect Q /\ D = (nu%:R : R) *: Q.
Proof.
move=> hNu hD hDZ.
have [S [Q [hS [hQ e]]]] :=
  @federer_4_2_26_representative_decomposition R h2 n m Full hFull nu hNu D hD.
have hDS : Cong nu D S.
  have [J hJ] := hQ.
  exists J; rewrite e addrAC subrr add0r scaler_nat.
  exact: nu_flat_size_multiple
  (rectifiable_current_is_integral_flat_supported hJ).
have hSZ := nu_congruent_trans (nu_congruent_sym hDS) hDZ.
have hSZ0 : S = 0.
  apply: current_mass_zero_implies_zero.
  rewrite -(@nu_closure_full_representative_mass R h2 n nu m hFull S hNu hS).
  rewrite (federer_4_2_26_mass_congruence hSZ).
  exact: nu_deformation_zero_mass.
exists Q; by rewrite e hSZ0 add0r.
Qed.

(** Source for [federer_4_2_26_odd_representatives_unique]:
    the odd-modulus assertion of 4.2.26, p. 432. The
    coefficient bound of the difference stays strictly
    below the least nonzero literal modular multiple. *)
Theorem federer_4_2_26_odd_representatives_unique k (S T : C) :
  Balanced k.*2.+1 S -> Balanced k.*2.+1 T -> Cong k.*2.+1 S T -> S = T.
Proof.
move=> hS hT hST.
case: (posnP k) hS hT hST => [->|hk] hS hT hST.
  by rewrite (nu_representative_one_zero hS) (nu_representative_one_zero hT).
pose nu := k.*2.+1.
pose c := (nu%:R : R).
have hNu : (0 < nu)%N by rewrite /nu.
have hc : 0 < c by rewrite /c ltr0n.
pose D := S - T.
have hDR := @nu_flat_global_rect_sub R h2 n Full hFull m S T hS.1 hT.1.
have hDT := @nu_congruent_sub R h2 n Full hFull nu m S T T T hST
  (@nu_deformation_congruent_refl R h2 n Full hFull nu m T).
rewrite subrr in hDT.
have [Q [hQ eDQ]] := nu_representative_literal_multiple hNu hDR hDT.
have hSRep := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hS.1).2.
have hTRep := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hT.1).2.
have hTNegR : Rect (-T).
  have [J hJ] := hT.1.
  exists J; exact: rectifiable_current_negate hJ.
have hNTRep := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hTNegR).2.
have hDRep := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hDR).2.
have hQF := (rectifiable_current_is_flat_finite_mass hQ).2.
have hQRep := current_finite_mass_representation hQF.
have hCQRect : Rect (c *: Q) by rewrite -eDQ.
have hCQRep : Rep (c *: Q) by rewrite -eDQ.
have eV A : Var D hDRep A = (c%:E * Var Q hQRep A)%E.
  have eS := @nu_representative_variation_positive_scale R h2 n m Q c hQRep
  hCQRep
    hc hQF (rectifiable_current_compact_support hQ)
    (rectifiable_current_compact_support hCQRect) A.
  suff hChange (Z : C) (hZ : Rep Z) : Z = c *: Q ->
      Var Z hZ A = (c%:E * Var Q hQRep A)%E.
    exact: hChange D hDRep eDQ.
  move=> e; subst Z.
  by rewrite (Prop_irrelevance hZ hCQRep).
have eNeg : Var (-T) hNTRep = Var T hTRep.
  rewrite !current_open_ambient_variation_actual.
  by rewrite (@nu_current_variation_negate R h2 n Full hFull m T hTRep hNTRep).
have hBound A : (Var D hDRep A <= ((k.*2)%:R : R)%:E * H A)%E.
  have hTriangle : (Var D hDRep A <= Var S hSRep A + Var (-T) hNTRep A)%E.
    rewrite !current_open_ambient_variation_actual /measure_pushforward.
    exact: (@current_variation_subadditive R h2 n m Full hFull S (-T) hSRep
  hNTRep hDRep _).
  rewrite eNeg in hTriangle.
  apply: le_trans hTriangle _.
  have hSB := @nu_representative_odd_bound R h2 n m Full hFull k S hSRep hk
  hS A.
  have hTB := @nu_representative_odd_bound R h2 n m Full hFull k T hTRep hk
  hT A.
  apply: le_trans (leeD hSB hTB) _.
  have hk0 : (0 <= (k%:R : R)%:E)%E by rewrite lee_fin ler0n.
  by rewrite -(ge0_muleDl (H A) hk0 hk0) -EFinD -natrD addnn.
pose b := ((k.*2)%:R : R) / c.
have hb : 0 <= b by rewrite /b divr_ge0 ?ler0n ?ltW.
have hb1 : b < ((1 %/ 2).+1)%:R.
  rewrite /b /= ltr_pdivrMr // mul1r /c /nu.
  by rewrite ltr_nat ltnSn.
have hBQ A : (Var Q hQRep A <= b%:E * H A)%E.
  move: (hBound A); rewrite eV -(lee_pdivlMl _ _ hc) muleA -EFinM.
  by rewrite /b [c^-1 * _]mulrC.
have hQ1 := @nu_representative_bound_round R h2 n m Full hFull 1%N Q hQRep b
  (ltn0Sn 0) hQ hb hb1 hBQ.
have h0 : D = 0 by rewrite /D eDQ (nu_representative_one_zero hQ1) scaler0.
apply/eqP; by rewrite -subr_eq0 -/D h0.
Qed.
End NuRepresentativeOdd.
