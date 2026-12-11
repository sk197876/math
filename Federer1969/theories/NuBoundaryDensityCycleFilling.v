(** Federer (1969), 4.2.15, pp. 411--412, modulo nu on p. 431.
    The filling of a finite-mass modular cycle uses the very same
    cubical gap as 4.2.10. The integral-class postcondition is not
    needed for the flat error of a local ball replacement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions FlatChainsModNuCongruence
  FlatChainsModNuRepresentative FlatChainsModNuMass FlatChainsModNuNormalMass
  ExtendedPositivePower IntegralIsoperimetricTheorem DeformationTheoremStatement
  NuDeformationStatement NuDeformationClasses NuDeformationMassZero
  NuDeformationCubicalGap NuDeformationTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_boundary_density_unscale]: the finite positive scale
    cancels in the inequalities of Federer 4.2.9(2), p. 406, also for
    a priori infinite modulo-nu mass in the use on p. 431. *)
Local Lemma nu_boundary_density_unscale (R : realType) (a : \bar R) (b r : R) :
  0 < r -> (a * r%:E <= (b * r)%:E)%E -> (a <= b%:E)%E.
Proof. by move=> hr; rewrite EFinM lee_pmul2r ?fin_numE ?lte_fin. Qed.

Section NuIsoperimetric.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Nnu d := (@nu_normal_mass R h2 n Full hFull nu d).
Local Notation cong d := (@nu_congruent R h2 n Full hFull nu d).
Local Notation flatMod d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation gamma d := (@deformation_theorem_constant R n d).

(** Source for [nu_boundary_density_cycle_filling_at_scale]:
    the cubical gap proof of Federer 4.2.10, p. 408, shows that
    whenever the mass is small at the chosen scale the homotopy
    already fills a finite-mass modular cycle. *)
Lemma nu_boundary_density_cycle_filling_at_scale j (T : C j.+1) (e : R) :
  (0 < nu)%N -> flatMod j.+1 T -> (Mnu j.+1 T < +oo)%E ->
  cong j (bd j T) 0 -> 0 < e ->
  ((gamma j.+1)%:E * Mnu j.+1 T <= (e ^+ j.+1)%:E)%E ->
  exists S : C j.+2, flatMod j.+2 S /\ cong j.+1 (bd j.+1 S) T /\
    (Mnu j.+2 S <= (gamma j.+1 * e)%:E * Mnu j.+1 T)%E.
Proof.
move=> hNu hTF hFinite hB he hSmall.
have eBM : Mnu j (bd j T) = 0%E.
  rewrite (@federer_4_2_26_mass_congruence R h2 n Full hFull nu j
    (bd j T) 0 hB).
  exact: nu_deformation_zero_mass.
have hNT : (Nnu j.+1 T < +oo)%E.
  by rewrite /nu_normal_mass eBM adde0.
pose a := fine (Mnu j.+1 T).
have eT : Mnu j.+1 T = a%:E.
  rewrite /a fineK //.
  by rewrite ge0_fin_numE ?nu_mass_ge0.
have ha : 0 <= a by move: (@nu_mass_ge0 R h2 n Full hFull nu j.+1 T);
  rewrite eT lee_fin.
pose g := gamma j.+1.
have hg : 0 <= g by rewrite /g /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have hScale : g * a <= e ^+ j.+1.
  by move: hSmall; rewrite eT -EFinM lee_fin.
have [P [Q [S hD]]] := @federer_4_2_26_deformation R h2 n nu j.+1
  hNu T e hTF hNT he.
have [hPP hQF hSF hDec] := nu_deformation_positive_parts hD.
have [hMP _ hMQ hMS] := nu_deformation_positive_mass hD.
have [hPS hPB] := nu_deformation_positive_skeleton hD.
have hx : 0 < (e ^+ j.+1)^-1 by rewrite invr_gt0 exprn_gt0.
have hxS : 0 < (e ^+ j.+2)^-1 by rewrite invr_gt0 exprn_gt0.
rewrite eBM mul0e adde0 in hMP.
rewrite eBM mul0e mule0 in hMQ.
have hQ0 : Mnu j.+1 Q = 0%E.
  apply/eqP; rewrite eq_le (@nu_mass_ge0 R h2 n Full hFull nu j.+1 Q) andbT.
  apply: (@nu_boundary_density_unscale R _ 0 _ hx).
  by rewrite mul0r.
have hQZ := @nu_deformation_mass_zero_congruent R h2 n Full hFull nu
  j.+1 Q hQF hQ0.
have hPBound : (Mnu j.+1 P <= (g * a)%:E)%E.
  apply: (@nu_boundary_density_unscale R _ _ _ hx).
  by move: hMP; rewrite eT -!EFinM mulrA.
have hPsmall : (Mnu j.+1 P < ((2 * e) ^+ j.+1)%:E)%E.
  apply: (le_lt_trans hPBound).
  have hUpper : ((g * a)%:E <= (e ^+ j.+1)%:E)%E by rewrite lee_fin.
  apply: (le_lt_trans hUpper).
  rewrite lte_fin exprMn.
  have hOne : (1 : R) <= 2 ^+ j by apply: exprn_ege1; rewrite ler1n.
  have hEps : 0 < e ^+ j.+1 := exprn_gt0 _ he.
  rewrite [2 ^+ j.+1]exprS.
  move: (2 ^+ j : R) (e ^+ j.+1) hOne hEps => u v hu hv.
  by clear -hu hv; nra.
have hPI := integral_polyhedral_current_is_integral hPP.
have [Z [hZI eP]] := @nu_deformation_dilated_skeleton_small_multiple
  R h2 n j nu e P hNu he hPI hPS hPB hPsmall.
have hPZ : cong j.+1 P 0.
  rewrite eP; exact: (@nu_deformation_cubical_multiple_congruence
    R h2 n j nu Z hZI).
have hPQZ := @nu_deformation_congruent_add R h2 n Full hFull nu j.+1
  P 0 Q 0 hPZ hQZ.
have hRefl := @nu_deformation_congruent_refl R h2 n Full hFull nu
  j.+1 (bd j.+1 S).
have hSumZ := @nu_deformation_congruent_add R h2 n Full hFull nu j.+1
  (P + Q) (0 + 0) (bd j.+1 S) (bd j.+1 S) hPQZ hRefl.
rewrite !add0r in hSumZ.
exists S; split; first exact: hSF.
split.
  exact: (nu_congruent_sym (nu_congruent_trans hDec hSumZ)).
have eScale : g * (a * (e ^+ j.+1)^-1) =
    g * a * e * (e ^+ j.+2)^-1.
  rewrite [e ^+ j.+2]exprS invfM !mulrA mulfK //.
  by rewrite gt_eqF.
have hSBound : (Mnu j.+2 S <= (g * a * e)%:E)%E.
  apply: (@nu_boundary_density_unscale R _ _ _ hxS).
  by move: hMS; rewrite eT -!EFinM eScale.
by rewrite eT -EFinM mulrAC.
Qed.

(** Source for [nu_boundary_density_cycle_filling]: the actual
    deformation and cubical gap used in Federer 4.2.10, p. 408,
    give a finite-mass filling also for modular normal cycles,
    before proving the filling belongs to the integral class. *)
Lemma nu_boundary_density_cycle_filling j (T : C j.+1) :
  (0 < nu)%N -> flatMod j.+1 T -> (Mnu j.+1 T < +oo)%E ->
  cong j (bd j T) 0 ->
  exists S : C j.+2, flatMod j.+2 S /\ cong j.+1 (bd j.+1 S) T /\
    (extended_positive_power (Mnu j.+2 S) (j.+1%:R / j.+2%:R) <=
      (gamma j.+1)%:E * Mnu j.+1 T)%E.
Proof.
move=> hNu hTF hFinite hB.
pose a := fine (Mnu j.+1 T).
have eT : Mnu j.+1 T = a%:E.
  rewrite /a fineK //.
  by rewrite ge0_fin_numE ?nu_mass_ge0.
have ha : 0 <= a by move: (@nu_mass_ge0 R h2 n Full hFull nu j.+1 T);
  rewrite eT lee_fin.
pose g := gamma j.+1.
have hg : 0 <= g by rewrite /g /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have [e [he hScale hRoot]] := isoperimetric_scale_choice j (mulr_ge0 hg ha).
have hSmall : (g%:E * Mnu j.+1 T <= (e ^+ j.+1)%:E)%E.
  by rewrite eT -EFinM lee_fin.
have [S [hS [hBd hSBound]]] := nu_boundary_density_cycle_filling_at_scale
  hNu hTF hFinite hB he hSmall.
exists S; split; first exact hS.
split; first exact hBd.
have hBound : (Mnu j.+2 S <= (g * a * e)%:E)%E.
  by move: hSBound; rewrite eT -EFinM mulrAC.
pose p := (j.+1%:R / j.+2%:R : R).
have hp : 0 < p by rewrite /p divr_gt0 ?ltr0n.
apply: (le_trans (@extended_positive_power_monotone R (Mnu j.+2 S)
  (g * a * e)%:E p (@nu_mass_ge0 R h2 n Full hFull nu j.+2 S) hBound hp)).
by rewrite /extended_positive_power eT -EFinM lee_fin.
Qed.
End NuIsoperimetric.
