(** Federer (1969), 4.2.19, p. 417, modulo nu on pp. 431--432:
    the normal mass of the residual deformation's filling. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal ring.
From Federer Require Import Hom NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary IntegralCurrentClassesUP
  FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuNormalMass FlatChainsModNuSplit
  FlatChainsModNuSplitAlgebra FlatChainsModNuSliceLimit
  FlatChainsModNuVariationNegate
  NuDeformationMassZero NuDeformationStatement NuDeformationClasses
  NuDeformationClassesAlgebra DeformationTheoremStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuStraighteningCorrectionMass.
Variable R : realType.

(** Source for [nu_straightening_inverse_power_step]: cancel one
    factor of the mesh in the scaled estimates of Federer 4.2.9(2),
    p. 406, as used in the correction on p. 417. *)
Local Lemma nu_straightening_inverse_power_step (e : R) d : e != 0 ->
  (e ^+ d)^-1 = e * (e ^+ d.+1)^-1.
Proof. by move=> he; rewrite exprS invfM mulrA mulfV // mul1r. Qed.

(** Source for [nu_straightening_unscale]: multiply out the positive
    common factor in the estimates of Federer 4.2.9(2), p. 406. *)
Local Lemma nu_straightening_unscale (a : \bar R) (b r : R) :
  0 < r -> (a * r%:E <= (b * r)%:E)%E -> (a <= b%:E)%E.
Proof. by move=> hr; rewrite EFinM lee_pmul2r ?fin_numE ?lte_fin. Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Nnu p := (@nu_normal_mass R h2 n Full hFull nu p).
Local Notation gamma p := (@deformation_theorem_constant R n p).

(** Source for [nu_straightening_deformation_normal_bound]: the
    last normal-mass estimate of Federer 4.2.19, p. 417, using the
    actual modular deformation of 4.2.26, p. 431. *)
Lemma nu_straightening_deformation_normal_bound j (D P Q : C j.+1)
    (S : C j.+2) (e : R) :
  gif j.+1 D -> (Mnu j.+1 D < +oo)%E -> (Mnu j (bd j D) < +oo)%E ->
  0 < e -> @nu_deformation_positive_conclusions R h2 n nu j e D P Q S ->
  (Nnu j.+2 S <= ((1 + gamma j.+1) * fine (Mnu j.+1 D) +
    e * (gamma j.+1 * (fine (Mnu j.+1 D) + 2 * fine (Mnu j (bd j D)))))%:E)%E.
Proof.
move=> hD hMD hMB he hDef.
pose a := fine (Mnu j.+1 D).
pose b := fine (Mnu j (bd j D)).
pose g := gamma j.+1.
have eD : Mnu j.+1 D = a%:E.
  by rewrite /a fineK // ge0_fin_numE ?nu_mass_ge0.
have eB : Mnu j (bd j D) = b%:E.
  by rewrite /b fineK // ge0_fin_numE ?nu_mass_ge0.
have [hP hQ _ hDec] := nu_deformation_positive_parts hDef.
have [hMP _ hMQ hMS] := nu_deformation_positive_mass hDef.
have hInv d := @nu_straightening_inverse_power_step e d (lt0r_neq0 he).
have hPos d : 0 < (e ^+ d)^-1 by rewrite invr_gt0 exprn_gt0.
rewrite eD eB in hMP; rewrite eB in hMQ; rewrite eD in hMS.
change (is_true ((Mnu j.+1 P * ((e ^+ j.+1)^-1)%:E <=
  (g * (a * (e ^+ j.+1)^-1 + b * (e ^+ j)^-1))%:E)%E)) in hMP.
change (is_true ((Mnu j.+1 Q * ((e ^+ j.+1)^-1)%:E <=
  (g * (b * (e ^+ j)^-1))%:E)%E)) in hMQ.
change (is_true ((Mnu j.+2 S * ((e ^+ j.+2)^-1)%:E <=
  (g * (a * (e ^+ j.+1)^-1))%:E)%E)) in hMS.
have eMP : g * (a * (e ^+ j.+1)^-1 + b * (e ^+ j)^-1) =
    (g * (a + e * b)) * (e ^+ j.+1)^-1.
  rewrite (hInv j); ring.
have eMQ : g * (b * (e ^+ j)^-1) = (g * e * b) * (e ^+ j.+1)^-1.
  rewrite (hInv j); ring.
have eMS : g * (a * (e ^+ j.+1)^-1) = (g * e * a) * (e ^+ j.+2)^-1.
  rewrite (hInv j.+1); ring.
rewrite eMP in hMP; rewrite eMQ in hMQ; rewrite eMS in hMS.
have hMP' := nu_straightening_unscale (hPos j.+1) hMP.
have hMQ' := nu_straightening_unscale (hPos j.+1) hMQ.
have hMS' := nu_straightening_unscale (hPos j.+2) hMS.
have hPG : gif j.+1 P.
  exact: (nu_deformation_in_class_flat
    (@nu_deformation_poly_class_of_polyhedral R h2 n nu j.+1 P hP)).
have hPQ := nu_gif_sub hPG (nu_gif_neg hQ).
rewrite opprK in hPQ.
have eBd := nu_congruent_sub hDec
  (@nu_deformation_congruent_refl R h2 n Full hFull nu j.+1 (P + Q)).
rewrite [P + Q + bd j.+1 S]addrC addrK in eBd.
have hBd : (Mnu j.+1 (bd j.+1 S) <= (a + g * (a + e * b) + g * e * b)%:E)%E.
  rewrite -(federer_4_2_26_mass_congruence eBd).
  have hD' := @federer_4_2_26_mass_subadditive R h2 n Full hFull nu j.+1
    D (-(P + Q)) hD (nu_gif_neg hPQ).
  rewrite nu_mass_negate eD in hD'.
  have hPQ' := @federer_4_2_26_mass_subadditive R h2 n Full hFull nu j.+1
    P Q hPG hQ.
  apply: le_trans hD' _.
  apply: le_trans (leeD (lexx _) hPQ') _.
  rewrite -[a + g * (a + e * b) + g * e * b]addrA !EFinD.
  exact: (leeD (lexx _) (leeD hMP' hMQ')).
rewrite /nu_normal_mass.
apply: le_trans (leeD hMS' hBd) _.
rewrite -EFinD lee_fin.
have -> : g * e * a + (a + g * (a + e * b) + g * e * b) =
    (1 + g) * a + e * (g * (a + 2 * b)) by ring.
exact: lexx.
Qed.
End NuStraighteningCorrectionMass.
