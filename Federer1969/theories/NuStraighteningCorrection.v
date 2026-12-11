(** Federer (1969), 4.2.19, p. 417, modulo nu on pp. 431--432:
    deformation converts a small residual into a polyhedral class. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal lra ring.
From Federer Require Import Hom NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanClosedSupportTube CurrentSpaces CurrentBoundary
  CurrentSupportGeometry
  IntegralCurrentClassesUP PolyhedralCurrentUnion PolyhedralCurrentBoundary
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuNormalMass
  FlatChainsModNuPolyhedral
  NuDeformationMassZero NuDeformationStatement NuDeformationClasses
  NuDeformationClassesAlgebra NuDeformationTheorem DeformationTheoremStatement
  NuStraighteningSupport NuStraighteningCorrectionMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuStraighteningCorrection.
Variable R : realType.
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
Local Notation cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation sn p := (@nu_support R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Nnu p := (@nu_normal_mass R h2 n Full hFull nu p).
Local Notation gamma p := (@deformation_theorem_constant R n p).
Local Notation polyInt p :=
  (@is_integral_polyhedral_current R h2 n p Full hFull).
Local Notation pcs p := (@nu_polyhedral_classes R h2 n Full hFull nu p).
Local Notation ics p := (@nu_integral_classes R h2 n Full hFull nu p).
Local Notation cl p := (@nu_deformation_in_class R h2 n nu p).
Local Notation polyMod p := (cl p (pcs p)).
Local Notation intMod p := (cl p (ics p)).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [nu_straightening_correction]: the last step of Federer
    4.2.19, p. 417, uses deformation with a small mesh after the
    local flattening and the finite sum of polyhedral approximants.
    Here the deformation and the class conclusions are modulo nu. *)
Theorem nu_straightening_correction j (U P0 : C j.+1) (K : set X)
    (rho eta : R) :
  (0 < nu)%N -> intMod j.+1 U -> polyMod j (bd j U) -> polyInt j.+1 P0 ->
  sn j.+1 U `|` spt j.+1 P0 `<=` K -> 0 < rho -> 0 < eta ->
  (((1 + gamma j.+1)%:E * Mnu j.+1 (U - P0)) < (eta / 2)%:E)%E ->
  exists A : C j.+1, exists S : C j.+2,
    polyMod j.+1 A /\ intMod j.+2 S /\ cong j.+1 U (A + bd j.+1 S) /\
    (Nnu j.+2 S < eta%:E)%E /\ sn j.+1 A `|` sn j.+2 S `<=` tube K rho.
Proof.
move=> hNu hU hUB hP0 hK hrho heta hSmall.
pose D := U - P0.
have hP0c := @nu_deformation_poly_class_of_polyhedral R h2 n nu j.+1 P0 hP0.
have hP0i := @nu_deformation_poly_class_integral R h2 n nu j.+1 P0 hP0c.
have hIg := @nu_deformation_integral_classes_subgroup R h2 n nu j.+1.
have hDI : intMod j.+1 D := @nu_deformation_in_class_sub R h2 n nu j.+1
  (ics j.+1) U P0 hIg hU hP0i.
have hDF : gif j.+1 D := nu_deformation_in_class_flat hDI.
have hDN := @nu_deformation_integral_class_finite_normal_mass R h2 n nu
  j.+1 D hDI.
have hBdP0 : polyInt j (bd j P0).
  have [J hJ] := hP0; exists J.
  exact: (@integral_polyhedral_current_boundary_supported R h2 n j Full
    hFull J P0 hJ).
have hBdP0c := @nu_deformation_poly_class_of_polyhedral R h2 n nu j
  (bd j P0) hBdP0.
have hDbP : polyMod j (bd j D).
  rewrite /D linearB.
  exact: (@nu_deformation_in_class_sub R h2 n nu j (pcs j) (bd j U) (bd j P0)
    (@nu_deformation_poly_classes_subgroup R h2 n nu j) hUB hBdP0c).
have [hDR hDbR] :=
  (@nu_deformation_integral_class_positive R h2 n nu j D).1 hDI.
have hDM := @nu_deformation_rect_class_finite_mass R h2 n nu j.+1 D hDR.
have hDbM := @nu_deformation_rect_class_finite_mass R h2 n nu j (bd j D) hDbR.
pose a := fine (Mnu j.+1 D).
pose b := fine (Mnu j (bd j D)).
pose g := gamma j.+1.
have eD : Mnu j.+1 D = a%:E.
  by rewrite /a fineK // ge0_fin_numE ?nu_mass_ge0.
have eB : Mnu j (bd j D) = b%:E.
  by rewrite /b fineK // ge0_fin_numE ?nu_mass_ge0.
have ha : 0 <= a by rewrite -lee_fin -eD nu_mass_ge0.
have hb : 0 <= b by rewrite -lee_fin -eB nu_mass_ge0.
have hg : 0 <= g by rewrite /g /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have hBase : (1 + g) * a < eta / 2.
  by move: hSmall; rewrite -/D eD -EFinM lte_fin.
pose s := (2 * n%:R : R).
pose w := g * (a + 2 * b).
have hTwo : (0 : R) < 2 by rewrite ltr0n.
have hs : 0 <= s by rewrite /s mulr_ge0 ?ler0n.
have hw : 0 <= w := mulr_ge0 hg (addr_ge0 ha (mulr_ge0 (ltW hTwo) hb)).
have hSpos : 0 < s + 1 by lra.
have hWpos : 0 < w + 1 by lra.
have hEtaHalf : 0 < eta / 2 by rewrite divr_gt0.
pose e : R := Num.min (rho / (s + 1)) ((eta / 2) / (w + 1)).
have he0s : 0 < rho / (s + 1) := divr_gt0 hrho hSpos.
have he0w : 0 < (eta / 2) / (w + 1) := divr_gt0 hEtaHalf hWpos.
have he : 0 < e by rewrite /e lt_min he0s he0w.
have heS : e <= rho / (s + 1) by rewrite /e ge_min lexx.
have heW : e <= (eta / 2) / (w + 1) by rewrite /e ge_min lexx orbT.
have hRad : s * e <= rho.
  rewrite ler_pdivlMr // mulrDr mulr1 in heS.
  rewrite mulrC; lra.
have hError : e * w < eta / 2.
  rewrite ler_pdivlMr // in heW.
  rewrite mulrDr mulr1 in heW; lra.
have [P [Q [S hDef]]] := @federer_4_2_26_deformation R h2 n nu j.+1
  hNu D e hDF hDN he.
have [hP _ _ hDec] := nu_deformation_positive_parts hDef.
have hPC := @nu_deformation_poly_class_of_polyhedral R h2 n nu j.+1 P hP.
have hQC := nu_deformation_positive_polyhedral_boundary hDef hDbP.
have [_ hSI] := nu_deformation_positive_integral hDef hDI.
have [_ hAdd _] := @nu_deformation_in_class_subgroup R h2 n nu j.+1
  (pcs j.+1) (@nu_deformation_poly_classes_subgroup R h2 n nu j.+1).
pose A := P0 + (P + Q).
have hAC : polyMod j.+1 A := hAdd P0 (P + Q) hP0c (hAdd P Q hPC hQC).
have hC := @nu_deformation_congruent_add R h2 n Full hFull nu j.+1
  P0 P0 D (P + Q + bd j.+1 S)
  (@nu_deformation_congruent_refl R h2 n Full hFull nu j.+1 P0) hDec.
rewrite /D [P0 + (U - P0)]addrC subrK addrA in hC.
have hNorm := @nu_straightening_deformation_normal_bound R h2 n nu j
  D P Q S e hDF hDM hDbM he hDef.
have hSN : (Nnu j.+2 S < eta%:E)%E.
  apply: le_lt_trans hNorm _; rewrite lte_fin -/a -/b -/g -/w.
  have heTot := ltrD hBase hError.
  have hHalf : eta / 2 + eta / 2 = eta by field; rewrite ?pnatr_eq0.
  by rewrite hHalf in heTot.
have hP0K : sn j.+1 P0 `<=` K.
  move=> x hx; apply: hK; right.
  exact: (@federer_4_2_26_support_subset R h2 n Full hFull nu j.+1 P0
    (nu_deformation_in_class_flat hP0c) x hx).
have hDK : sn j.+1 D `<=` K.
  move=> x hx; have [hxU|hxP] := @nu_straightening_support_sub R h2 n nu
    j.+1 U P0 x hx.
    by apply: hK; left.
  exact: hP0K hxP.
have hDbK : sn j (bd j D) `<=` K :=
  subset_trans (@nu_straightening_support_boundary R h2 n nu j D) hDK.
have hDT := euclidean_closed_support_tube_mono hDK hRad.
have hDbT := euclidean_closed_support_tube_mono hDbK hRad.
have [hPS hBQ] := nu_deformation_positive_support hDef.
have hPT : sn j.+1 P `<=` tube K rho.
  by move=> x hx; apply: hDT; apply: hPS; left.
have hQT : sn j.+1 Q `<=` tube K rho.
  by move=> x hx; apply: hDbT; apply: hBQ; right.
have hST : sn j.+2 S `<=` tube K rho.
  by move=> x hx; apply: hDT; apply: hPS; right.
have hPQT : sn j.+1 (P + Q) `<=` tube K rho.
  move=> x hx; have [hxP|hxQ] := @nu_straightening_support_add R h2 n nu
    j.+1 P Q x hx; [exact: hPT hxP|exact: hQT hxQ].
exists A, S; split=> //; split=> //; split=> //; split=> // x [hx|hx].
  have [hx0|hxPQ] := @nu_straightening_support_add R h2 n nu
    j.+1 P0 (P + Q) x hx; last exact: hPQT hxPQ.
  exact: (@euclidean_closed_support_tube_includes R n K rho (ltW hrho) x
    (@hP0K x hx0)).
exact: hST hx.
Qed.
End NuStraighteningCorrection.
