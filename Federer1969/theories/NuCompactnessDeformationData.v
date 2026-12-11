(** Federer (1969), 4.2.17, p. 415, and 4.2.26, p. 432.
    The actual deformation with a common bounded cubical
    carrier gives approximations with uniformly small flat
    errors at each mesh. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentSupportGeometry
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuNormalMass
  FlatChainsModNuCongruence FlatCompactnessDeformation
  DeformationTheoremStatement
  NuDeformationMassZero NuCompactnessFlatError NuCompactnessCubicalCodes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessDeformationData.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation Intg d := (@is_integral_current R h2 n Full hFull d).
Local Notation IF J d :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull d J).
Local Notation GIF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Fnu J d := (@nu_flat_size R h2 n Full hFull J nu d).
Local Notation Cong d := (@nu_congruent R h2 n Full hFull nu d).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Nnu d := (@nu_normal_mass R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation grid e d := (@deformation_dilated_skeleton R n e d).
Local Notation bdgrid e d := (@nu_compactness_cubical_boundary_support
  R h2 n e d).
Local Notation Poly d := (@is_integral_polyhedral_current R h2 n d Full hFull).
Local Notation gam := (@deformation_theorem_constant R n).
Variable K : Index.

(** Source for [nu_compactness_bounded_deformation]:
    the parts, homotopy mass bounds and skeleton support of
    Federer 4.2.26, p. 431. At each mesh the ordinary cubical
    terms have a common compact carrier, as used on p. 432. *)
Definition nu_compactness_bounded_deformation m : Prop :=
  forall e : R, 0 < e -> exists D : Index,
  match m with
  | 0%N => forall T : C 0%N, IF K 0%N T -> (Nnu 0%N T < +oo)%E ->
      exists (P : C 0%N) (S : C 1%N),
        [ /\ Poly 0%N P, GIF 1%N S, Cong 0%N T (P + Bd 0%N S) &
          [ /\ spt 0%N P `<=` car D, spt 0%N P `<=` grid e 0%N &
            (Mnu 1%N S <= (gam 0%N * e)%:E * Mnu 0%N T)%E ] ]
  | j.+1 => forall T : C j.+1, IF K j.+1 T -> (Nnu j.+1 T < +oo)%E ->
      exists (P Q : C j.+1) (S : C j.+2),
        [ /\ Poly j.+1 P, GIF j.+1 Q, GIF j.+2 S,
          Cong j.+1 T (P + Q + Bd j.+1 S) &
          [ /\ spt j.+1 P `<=` car D, spt j.+1 P `<=` grid e j.+1,
            spt j (Bd j P) `<=` grid e j,
            (Mnu j.+1 Q <= (gam j.+1 * e)%:E * Mnu j (Bd j T))%E &
            (Mnu j.+2 S <= (gam j.+1 * e)%:E * Mnu j.+1 T)%E ] ]
  end.

(** Source for [nu_compactness_deformation_approximation]:
    the cubical terms approximate the original currents in
    the flat size, uniformly on the bounded normal-mass
    family of Federer 4.2.26, p. 432. *)
Lemma nu_compactness_deformation_approximation m (c e : R) :
  nu_compactness_bounded_deformation m -> 0 < e ->
  exists D : Index, forall T : C m, IF K m T -> (Nnu m T <= c%:E)%E ->
    exists P : C m,
      [ /\ Intg m P, spt m P `<=` car D, spt m P `<=` grid e m,
        bdgrid e m P & exists E : Index,
          (Fnu E m (T - P) <= (gam m * e * c)%:E)%E ].
Proof.
case: m => [|j] hDef he.
  have [D hD] := hDef e he; exists D=> T hT hMT.
  have [P [S [hP hS hDec [hPBound hGrid hSM]]]] :=
    hD T hT (le_lt_trans hMT (ltry _)).
  have hQ0 : GIF 0%N (0 : C 0%N).
    exists K; exact: integral_flat_current_zero_supported.
  have hDec' : Cong 0%N T (P + 0 + Bd 0%N S) by rewrite addr0.
  have [E hE] := nu_compactness_deformation_flat_error hDec' hQ0 hS.
  rewrite nu_deformation_zero_mass add0e in hE.
  exists P; split=> //.
  - exact: (integral_polyhedral_current_is_integral hP).
  exists E; apply: le_trans hE (le_trans hSM _).
  rewrite EFinM; apply: lee_wpmul2l hMT.
  rewrite lee_fin.
  exact: mulr_ge0 (@flat_compactness_constant_ge0 R n _) (ltW he).
have [D hD] := hDef e he; exists D=> T hT hNT.
have [P [Q [S [hP hQ hS hDec [hPBound hGrid hBGrid hQM hSM]]]]] :=
  hD T hT (le_lt_trans hNT (ltry _)).
have [E hE] := nu_compactness_deformation_flat_error hDec hQ hS.
exists P; split=> //.
  exact: (integral_polyhedral_current_is_integral hP).
exists E; apply: le_trans hE _.
have h0T := @nu_mass_ge0 R h2 n Full hFull nu j.+1 T.
have h0B := @nu_mass_ge0 R h2 n Full hFull nu j (Bd j T).
have hSum : (Mnu j.+1 Q + Mnu j.+2 S <=
    (gam j.+1 * e)%:E * Nnu j.+1 T)%E.
  rewrite /nu_normal_mass [(Mnu j.+1 T + _)%E]addeC.
  rewrite (ge0_muleDr _ h0B h0T).
  exact: leeD hQM hSM.
apply: le_trans hSum _; rewrite EFinM.
apply: lee_wpmul2l hNT.
rewrite lee_fin.
exact: mulr_ge0 (@flat_compactness_constant_ge0 R n _) (ltW he).
Qed.
End NuCompactnessDeformationData.
