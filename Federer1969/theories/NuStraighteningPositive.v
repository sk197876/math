(** Federer (1969), 4.2.19, pp. 415–417 for
    (4.2.20)^nu, p. 432. A small modular residual after
    the near-identity map is removed by deformation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic CurrentSpaces CurrentBoundary
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  CurrentFlatLipschitzPushforwardSealed FlatChainsModNuCongruence
  FlatChainsModNuMass
  FlatChainsModNuPolyhedral NuDeformationStatement DeformationTheoremStatement
  EuclideanClosedSupportTube NuApproximationStatement NuApproximationMassStep
  NuStraighteningStatement NuStraighteningCorrection NuClosureConsequences.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuStraighteningPositive.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation sup m := (@nu_support R h2 n Full hFull nu m).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation gamma m := (@deformation_theorem_constant R n m).

(** Source for [nu_straightening_positive]: the straightening
    lemma of 4.2.19, pp. 415–417, for the variant of 4.2.20
    stated modulo nu in Federer 4.2.26, p. 432. *)
Theorem nu_straightening_positive :
  (0 < nu)%N -> @nu_straightening_positive_statement R h2 n nu.
Proof.
move=> hNu j T d hT hB hd.
pose c := 1 + gamma j.+1.
have hGamma : 0 <= gamma j.+1.
  by rewrite /deformation_theorem_constant mulr_ge0 ?exprn_ge0 ?ler0n.
have hc : 0 < c.
  apply: lt_le_trans ltr01 _.
  by rewrite /c lerDl hGamma.
have hd2 : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
pose e := (d/2)/c.
have he : 0 < e by rewrite /e divr_gt0.
have [hTI hTN] := (@federer_4_2_26_integral_class_finite_normal_mass
  R h2 n nu hNu j.+1 T).1 hT.
have hTF := integral_flat_current_is_flat hTI.
have [P [f [g [hf [hP [hPS [hG [_ [_ [hUI [hUN [hUS [hUB heU]]]]]]]]]]]]] :=
  @nu_approximation_mass_step R h2 n nu j T hTF (d/2) e hNu hTI hTN hB hd2 he.
set U := @CurrentFlatLipschitzPushforward.value R h2 n n j.+1 Full Full
  hFull hFull f (fun _ _ => I) hf T hTF in hUI hUN hUS hUB heU.
have hUM := (@federer_4_2_26_integral_class_finite_normal_mass
  R h2 n nu hNu j.+1 U).2 (conj hUI hUN).
have hK : sup j.+1 U `|` @current_support R h2 n Full hFull j.+1 P `<=`
    tube (sup j.+1 T) (d/2).
  by move=> x [hx|hx]; [exact: hUS x hx|exact: hPS x hx].
have hSmall : (c%:E * @nu_mass R h2 n Full hFull nu j.+1 (U-P) < (d/2)%:E)%E.
  have eC : c * e = d/2 by rewrite [c * e]mulrC /e (divfK (lt0r_neq0 hc)).
  have hFinC : c%:E \is a fin_num by rewrite fin_numE.
  have hCp : (0 < c%:E)%E by rewrite lte_fin.
  by rewrite -eC EFinM (@lte_pmul2l R _ hFinC hCp).
have [A [S [hA [hSI [hD [hError hSupp]]]]]] :=
  @nu_straightening_correction R h2 n nu j U P (tube (sup j.+1 T) (d/2))
    (d/2) d hNu hUM hUB hP hK hd2 hd hSmall.
exists A, S, f, g; constructor=> //.
- move=> hf' hTF'.
  have -> : hf' = hf := Prop_irrelevance _ _.
  have -> : hTF' = hTF := Prop_irrelevance _ _.
  exact hD.
- move=> x hx.
  have hX := @euclidean_closed_support_tube_nested R n (sup j.+1 T) (d/2)
    (d/2) x (hSupp x hx).
  by rewrite -splitr in hX.
have hdd : d/2 <= d by clear -hd; lra.
constructor.
- exact: nu_approximation_diffeomorphism hG.
- move=> x y; apply: le_trans (nu_approximation_forward_bound hG x y) _.
  apply: ler_wpM2r.
    exact: real_seminorm_nonnegative hNX.1 _.
  by rewrite lerD2l.
- move=> x y; apply: le_trans (nu_approximation_inverse_bound hG x y) _.
  apply: ler_wpM2r.
    exact: real_seminorm_nonnegative hNX.1 _.
  by rewrite lerD2l.
- move=> x; exact: le_trans (nu_approximation_displacement hG x) hdd.
move=> x hx.
apply: (@nu_approximation_fixed_outside R n (sup j.+1 T) (d/2) f g hG x) => a
  ha.
exact: le_trans hdd (hx a ha).
Qed.
End NuStraighteningPositive.
