(** Federer (1969), 4.2.26, p. 431, (4.2.10)^nu.
    Reduction of the actual integer coefficient in each open cube
    gives a representative. Hence the ordinary cubical mass gap
    applies to the least modulo-nu mass, at every positive mesh. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentMassSealed CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  FlatChainsModNuCongruence FlatChainsModNuSize FlatChainsModNuMass
  CubicalSkeleton IntegralIsoperimetricCubeGap IntegralIsoperimetricDilation
  CurrentDilation FlatBoxRigidityBox CurrentFlatLipschitzPushforwardSealed
  NormalTopCoefficient NuMassPushBound NuRepresentativeDefinition
  NuRepresentativeMass NuRepresentativeSignedBalance
  NuDeformationCubicalChains NuDeformationCubicalDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubicalGap.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k nu : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation bd := (@current_boundary R h2 n k Full hFull).
Local Notation Mt := (@CurrentMass.value R h2 n m Full hFull).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation congruent := (@nu_congruent R h2 n Full hFull nu m).
Local Notation integral := (@is_integral_current R h2 n Full hFull m).
Local Notation representative := (@nu_representative R h2 n Full hFull nu m).
Local Notation D a := (@current_dilation_map R n a).
Local Notation hI := (fun (_ : X) (_ : True) => Logic.I).
Local Notation hL a := (@flat_box_affine_local R n n (D a)
  (@isoperimetric_dilation_affine R n a)).
Local Notation push a := (@CurrentFlatLipschitzPushforward.value R h2
  n n m Full Full hFull hFull (D a) hI (hL a)).

(** Source for [nu_deformation_cubical_multiple_congruence]: an
    actual multiple of nu of an integral current is congruent to zero
    under the definition of Federer 4.2.26, p. 424. *)
Lemma nu_deformation_cubical_multiple_congruence (Q : C m) :
  integral Q -> congruent (Q *+ nu) 0.
Proof.
move=> hQ.
have [K hK] := rectifiable_current_is_integral_flat
  (integral_current_is_rectifiable hQ).
exists K; rewrite subr0.
exact: (@nu_flat_size_multiple R h2 n Full hFull K nu m Q hK).
Qed.

(** Source for [nu_deformation_unit_skeleton_small_multiple]: the
    modulus version of the unit-skeleton step in Federer 4.2.10,
    p. 408, as used in 4.2.26, p. 431. Vanishing of the balanced
    representative gives a literal integral multiple of nu. *)
Lemma nu_deformation_unit_skeleton_small_multiple (P : C m) :
  (0 < nu)%N -> integral P -> spt m P `<=` cubical_skeleton n m ->
  spt k (bd P) `<=` cubical_skeleton n k -> (Mnu P < (2 ^+ m)%:E)%E ->
  exists Q : C m, integral Q /\ P = Q *+ nu.
Proof.
move=> hNu hP hS hB hSmall.
have [q [z [c [hInj hZ eP]]]] :=
  @cubical_skeleton_integral_injective_span R h2 k n P hP hS hB.
pose cR := fun j => nu_signed_residue nu (c j).
pose cQ := fun j => nu_signed_quotient nu (c j).
pose S := @nu_deformation_cubical_chain R h2 n k q z cR.
pose Q := @nu_deformation_cubical_chain R h2 n k q z cQ.
have [hSInt hSS hSB] :=
  @nu_deformation_cubical_chain_laws R h2 n k q z cR hZ.
have [hQInt _ _] := @nu_deformation_cubical_chain_laws R h2 n k q z cQ hZ.
have eP' : P = S + Q *+ nu.
  rewrite eP /S /Q /nu_deformation_cubical_chain -scaler_nat scaler_sumr
    -big_split.
  apply: eq_bigr=> j _.
  rewrite /= scalerA -scalerDl.
  by rewrite (@nu_signed_balance_laws R nu hNu (c j)).1.
have hRect := integral_current_is_rectifiable hSInt.
have hRep : representative S.
  split; first exact: hRect.
  have hFin := (rectifiable_current_is_flat_finite_mass hRect).2.
  pose hSRep := @current_finite_mass_representation R h2 n m Full hFull S hFin.
  exists hSRep.
  apply: (@nu_deformation_cubical_chain_variation_bound R h2 n k q z cR hZ
    hSRep (nu%:R / 2) _ hInj).
  - by rewrite divr_ge0 // ler0n.
  move=> j; exact: (@nu_signed_balance_laws R nu hNu (c j)).2.
have hCong0 := @nu_deformation_cubical_multiple_congruence Q hQInt.
have hCong : congruent P S.
  have [K hK] := hCong0; exists K.
  rewrite subr0 in hK.
  by rewrite eP' [S + _]addrC addrK.
have hMassGeneric (hU : forall x, Full x -> norm_domain_interior NX Full x) :
    forall T : @current_space R h2 n Full hU m,
      @nu_representative R h2 n Full hU nu m T ->
      @nu_mass R h2 n Full hU nu m T =
      @CurrentMass.value R h2 n m Full hU T.
  have -> : hU = @normal_top_base_interior R n := Prop_irrelevance _ _.
  move=> T hT.
  exact: (@federer_4_2_26_representative_mass R h2 n m nu T hNu hT).
have eS := hMassGeneric hFull S hRep.
have eMod := @federer_4_2_26_mass_congruence R h2 n Full hFull nu m P S hCong.
have hSmallS : (Mt S < (2 ^+ m)%:E)%E by rewrite -eS -eMod.
have hSZ :=
  @cubical_skeleton_integral_mass_gap R h2 k n S hSInt hSS hSB hSmallS.
exists Q; split=> //.
by rewrite eP' hSZ add0r.
Qed.

(** Source for [nu_deformation_dilated_skeleton_small_multiple]: in
    the Federer 4.2.26, p. 431, variant of 4.2.10, the actual
    cubical chain of mesh 2 eps is an integral multiple of nu
    if its modulo-nu mass is strictly below one cell. *)
Lemma nu_deformation_dilated_skeleton_small_multiple (eps : R) (P : C m) :
  (0 < nu)%N -> 0 < eps -> integral P ->
  spt m P `<=` [set eps *: x | x in cubical_skeleton n m] ->
  spt k (bd P) `<=` [set eps *: x | x in cubical_skeleton n k] ->
  (Mnu P < ((2 * eps) ^+ m)%:E)%E ->
  exists Q : C m, integral Q /\ P = Q *+ nu.
Proof.
move=> hNu he hSI hS hB hSmall.
have hIF := rectifiable_current_is_integral_flat
  (integral_current_is_rectifiable hSI).
have hFlat : Flat P := integral_flat_current_is_flat hIF.
pose P' := push eps^-1 P hFlat.
have [hPI hPS hPB] := @nu_deformation_undilate_skeleton R h2 n k
  eps P hFlat he hSI hS hB.
have hinv : 0 < eps^-1 by rewrite invr_gt0.
have hLip := @isoperimetric_dilation_lipschitz R n eps^-1 Full (ltW hinv).
have hBound := @federer_4_2_26_mass_pushforward_bound R h2 n n Full Full
  hFull hFull (D eps^-1) hI (hL eps^-1) nu m P hFlat eps^-1 hIF hLip.
have hP' : (Mnu P' < (2 ^+ m)%:E)%E.
  apply: (le_lt_trans hBound).
  have eScale : eps^-1 ^+ m * (2 * eps)^+ m = 2 ^+ m.
    by rewrite -exprMn mulrCA mulVf ?mulr1 ?gt_eqF.
  by rewrite -eScale EFinM lte_pmul2l ?fin_numE ?lte_fin ?exprn_gt0.
have [Q [hQI eQ]] := @nu_deformation_unit_skeleton_small_multiple
  P' hNu hPI hPS hPB hP'.
exact: (@nu_deformation_dilate_integral_multiple R h2 n k nu eps
  P hFlat Q he hQI eQ).
Qed.

(** Source for [federer_4_2_26_dilated_cubical_mass_gap]: the
    actual modulo-nu mass of a cubical chain of mesh 2 eps is at
    least one cell whenever its class is nonzero, giving the
    vanishing step of (4.2.10)^nu in Federer 4.2.26, p. 431. *)
Theorem federer_4_2_26_dilated_cubical_mass_gap (eps : R) (P : C m) :
  (0 < nu)%N -> 0 < eps -> integral P ->
  spt m P `<=` [set eps *: x | x in cubical_skeleton n m] ->
  spt k (bd P) `<=` [set eps *: x | x in cubical_skeleton n k] ->
  ~ congruent P 0 -> (((2 * eps) ^+ m)%:E <= Mnu P)%E.
Proof.
move=> hNu he hP hS hB hNZ.
rewrite leNgt; apply/negP=> hSmall; apply: hNZ.
have [Q [hQI ->]] := @nu_deformation_dilated_skeleton_small_multiple
  eps P hNu he hP hS hB hSmall.
exact: (@nu_deformation_cubical_multiple_congruence Q hQI).
Qed.
End CubicalGap.
