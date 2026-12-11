(** Federer (1969), 4.2.26, p. 431, (4.2.10)^nu.
    The printed argument of 4.2.10, p. 408, applies to the actual
    modulo-nu deformation. Q has zero mass modulo nu and P is below
    the cubical mass gap, leaving the class of the boundary of S. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions FlatChainsModNuCongruence
  FlatChainsModNuRepresentative FlatChainsModNuMass FlatChainsModNuNormalMass
  ExtendedPositivePower IntegralIsoperimetricTheorem DeformationTheoremStatement
  NuDeformationStatement NuDeformationClasses NuDeformationMassZero
  NuDeformationCubicalGap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_isoperimetric_unscale]: the finite positive scale
    cancels in the inequalities of Federer 4.2.9(2), p. 406, also for
    a priori infinite modulo-nu mass in the use on p. 431. *)
Local Lemma nu_isoperimetric_unscale (R : realType) (a : \bar R) (b r : R) :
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
Local Notation intMod d := (@nu_deformation_in_class R h2 n nu d
  (@nu_integral_classes R h2 n Full hFull nu d)).
Local Notation gamma d := (@deformation_theorem_constant R n d).

(** Source for [nu_isoperimetric_theorem_statement]: Federer
    4.2.26, p. 431, (4.2.10)^nu. The filling is in the actual
    integral class, its boundary represents the given cycle, and
    mass is the original modulo-nu mass. The printed positive-degree
    boundary convention of 4.1.7 and 4.2.10 gives no degree-zero claim. *)
Definition nu_isoperimetric_theorem_statement m : Prop :=
  (0 < nu)%N ->
  match m with
  | 0%N => True
  | j.+1 => forall T : C j.+1, intMod j.+1 T -> cong j (bd j T) 0 ->
      exists S : C j.+2, intMod j.+2 S /\ cong j.+1 (bd j.+1 S) T /\
        (extended_positive_power (Mnu j.+2 S) (j.+1%:R / j.+2%:R) <=
          (gamma j.+1)%:E * Mnu j.+1 T)%E
  end.

(** Source for [federer_4_2_26_isoperimetric_of_deformation]: apply the
    exact proof of Federer 4.2.10, p. 408, to (4.2.9)^nu on p. 431.
    The integral polyhedral representative P is in the actual cubical
    skeleton, so the gap for M^nu(P) gives the zero class modulo nu. *)
Theorem federer_4_2_26_isoperimetric_of_deformation m :
  @nu_deformation_theorem_statement R h2 n nu m ->
  nu_isoperimetric_theorem_statement m.
Proof.
case: m=> [_ _|j hDef hNu T hI hB]; first exact: Logic.I.
have hTF := @nu_deformation_in_class_flat R h2 n nu j.+1
  (@nu_integral_classes R h2 n Full hFull nu j.+1) T hI.
have hNT := @nu_deformation_integral_class_finite_normal_mass R h2 n nu
  j.+1 T hI.
have eBM : Mnu j (bd j T) = 0%E.
  rewrite (@federer_4_2_26_mass_congruence R h2 n Full hFull nu j
    (bd j T) 0 hB).
  exact: nu_deformation_zero_mass.
have hFinite : (Mnu j.+1 T < +oo)%E.
  by move: hNT; rewrite /nu_normal_mass eBM adde0.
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
have [P [Q [S hD]]] := hDef hNu T e hTF hNT he.
have [hPP hQF _ hDec] := nu_deformation_positive_parts hD.
have [hMP _ hMQ hMS] := nu_deformation_positive_mass hD.
have [hPS hPB] := nu_deformation_positive_skeleton hD.
have [_ hSI] := nu_deformation_positive_integral hD hI.
have hx : 0 < (e ^+ j.+1)^-1 by rewrite invr_gt0 exprn_gt0.
have hxS : 0 < (e ^+ j.+2)^-1 by rewrite invr_gt0 exprn_gt0.
rewrite eBM mul0e adde0 in hMP.
rewrite eBM mul0e mule0 in hMQ.
have hQ0 : Mnu j.+1 Q = 0%E.
  apply/eqP; rewrite eq_le (@nu_mass_ge0 R h2 n Full hFull nu j.+1 Q) andbT.
  apply: (@nu_isoperimetric_unscale R _ 0 _ hx).
  by rewrite mul0r.
have hQZ := @nu_deformation_mass_zero_congruent R h2 n Full hFull nu
  j.+1 Q hQF hQ0.
have hPBound : (Mnu j.+1 P <= (g * a)%:E)%E.
  apply: (@nu_isoperimetric_unscale R _ _ _ hx).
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
exists S; split; first exact: hSI.
split.
  exact: (nu_congruent_sym (nu_congruent_trans hDec hSumZ)).
have eScale : g * (a * (e ^+ j.+1)^-1) =
    g * a * e * (e ^+ j.+2)^-1.
  rewrite [e ^+ j.+2]exprS invfM !mulrA mulfK //.
  by rewrite gt_eqF.
have hSBound : (Mnu j.+2 S <= (g * a * e)%:E)%E.
  apply: (@nu_isoperimetric_unscale R _ _ _ hxS).
  by move: hMS; rewrite eT -!EFinM eScale.
pose p := (j.+1%:R / j.+2%:R : R).
have hp : 0 < p by rewrite /p divr_gt0 ?ltr0n.
apply: (le_trans (@extended_positive_power_monotone R (Mnu j.+2 S)
  (g * a * e)%:E p (@nu_mass_ge0 R h2 n Full hFull nu j.+2 S) hSBound hp)).
by rewrite /extended_positive_power eT -EFinM lee_fin.
Qed.
End NuIsoperimetric.
