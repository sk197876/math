(** Federer (1969), 4.2.13--14, pp. 410--411, modulo nu in
    4.2.26, p. 431. Convert the mass of the approximate projection
    and of the homotopy errors to a flat-size estimate in one index. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentMassSealed SmoothCompactSet IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuBoundary FlatChainsModNuCongruence
  IntegralCurrentInclusions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricFlatComparison.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation GIF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation rectIn J d :=
  (@is_rectifiable_current_supported_in R h2 n d Full hFull J).
Local Notation Ma d := (@CurrentMass.value R h2 n d Full hFull).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Fnu J d := (@nu_flat_size R h2 n Full hFull J nu d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation spt d := (@current_support R h2 n Full hFull d).

(** Source for [nu_deformation_integral_geometric_flat_comparison]:
    the 4.2.13 projection estimate used in the proof of 4.2.14,
    Federer p. 411, with the modular bounds of 4.2.26, pp. 424, 427.
    The modular projection can have larger ordinary mass. The two
    projected homotopy errors use their actual ordinary masses. *)
Lemma nu_deformation_integral_geometric_flat_comparison (J : Index)
    (T P A : C m) (B : C m.+1) :
  GIF m P ->
  spt m P `<=` norm_domain_interior NX (smooth_compact_carrier J) ->
  rectIn J m A -> rectIn J m.+1 B ->
  (Fnu J m T <= Fnu J m (T - (P + A + bd m B)) +
    (Mnu m P + Ma m A + Ma m.+1 B))%E.
Proof.
move=> hP hS hA hB.
have hFP := @federer_4_2_26_mass_flat_le R h2 n Full hFull nu J m P hP hS.
have hFA := @nu_flat_size_le_rect_mass R h2 n Full hFull nu J m A hA.
have hFB := @nu_flat_size_le_rect_mass R h2 n Full hFull nu J m.+1 B hB.
have hFdb := @federer_4_2_26_boundary_bound R h2 n Full hFull J nu m B.
have hAdd d (x y : C d) := @nu_flat_size_add_any R h2 n Full hFull nu J d x y.
have hProj : (Fnu J m (P + A + bd m B) <= Mnu m P + Ma m A + Ma m.+1 B)%E.
  apply: le_trans (hAdd _ _ _) _.
  apply: leeD; last exact: le_trans hFdb hFB.
  exact: le_trans (hAdd _ _ _) (leeD hFP hFA).
have eT : T = (T - (P + A + bd m B)) + (P + A + bd m B).
  by rewrite subrK.
rewrite {1}eT.
exact: le_trans (hAdd _ _ _) (leeD (lexx _) hProj).
Qed.
(** Source for [nu_deformation_integral_geometric_adjusted_flat_bound]:
    the 4.2.13 projection estimate for the corrected ordinary
    approximants of Federer 4.2.26, p. 431.  The exact homotopy
    multiple has zero size in the same compact index (p. 424). *)
Lemma nu_deformation_integral_geometric_adjusted_flat_bound (J : Index)
    (T P PB B HQ HA HN : C m) (HT HB : C m.+1) :
  GIF m P ->
  spt m P `<=` norm_domain_interior NX (smooth_compact_carrier J) ->
  rectIn J m PB -> rectIn J m B -> rectIn J m HQ -> rectIn J m HA ->
  rectIn J m HN -> rectIn J m.+1 HT -> rectIn J m.+1 HB ->
  T = ((bd m (HT - HB) + (HN *+ nu + (HQ + HA))) + (P - PB)) + B ->
  (Fnu J m T <=
    ((Ma m.+1 HT + Ma m.+1 HB) + (Ma m HQ + Ma m HA)) +
      (Mnu m P + Ma m PB) + Ma m B)%E.
Proof.
move=> hP hSP hPB hB hQ hA hN hT hTB eT.
have hRect d (X0 : C d) :=
  @nu_flat_size_le_rect_mass R h2 n Full hFull nu J d X0.
have hAdd d (x y : C d) := @nu_flat_size_add_any R h2 n Full hFull nu J d x y.
have hSub d (x y : C d) : (Fnu J d (x - y) <= Fnu J d x + Fnu J d y)%E.
  apply: le_trans (hAdd _ _ _) _.
  rewrite nu_flat_size_opp.
  exact: lexx.
have hBd : (Fnu J m (bd m (HT - HB)%R) <= Ma m.+1 HT + Ma m.+1 HB)%E.
  apply: le_trans (@federer_4_2_26_boundary_bound R h2 n Full hFull J nu m _) _.
  exact: le_trans (hSub _ _ _) (leeD (hRect _ _ hT) (hRect _ _ hTB)).
have hQA : (Fnu J m (HQ + HA) <= Ma m HQ + Ma m HA)%E.
  exact: le_trans (hAdd _ _ _) (leeD (hRect _ _ hQ) (hRect _ _ hA)).
have hZero : Fnu J m (HN *+ nu) = 0%E.
  exact: nu_flat_size_multiple
    (rectifiable_current_is_integral_flat_supported hN).
have hNQA : (Fnu J m (HN *+ nu + (HQ + HA)) <= Ma m HQ + Ma m HA)%E.
  apply: le_trans (hAdd _ _ _) _.
  by rewrite hZero add0e.
have hPBnd : (Fnu J m (P - PB) <= Mnu m P + Ma m PB)%E.
  apply: le_trans (hSub _ _ _) (leeD _ (hRect _ _ hPB)).
  exact: federer_4_2_26_mass_flat_le hP hSP.
rewrite {1}eT.
apply: le_trans (hAdd _ _ _) (leeD _ (hRect _ _ hB)).
apply: le_trans (hAdd _ _ _) (leeD _ hPBnd).
exact: le_trans (hAdd _ _ _) (leeD hBd hNQA).
Qed.
End NuGeometricFlatComparison.
