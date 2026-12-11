(** Federer (1969), 4.2.15, pp. 411--412, modulo nu on p. 431:
    a ball boundary of small modular mass admits a replacement
    of at most one quarter of the ball mass. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentBoundary
  CurrentBoundarySquared CurrentBoundarySupport CurrentSupportGeometry
  CurrentMassSealed SmoothCompactSet IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  IntegralCurrentAlgebra RectifiableCurrentAlgebra RectifiableCurrentWitnesses
  RectifiableZeroPolyhedral FiniteIntegerPointMassGap PolyhedralCurrentUnion
  FlatChainsModNuCongruence FlatChainsModNuRepresentative FlatChainsModNuSize
  FlatChainsModNuMass NuRepresentativeDefinition NuRepresentativeDecomposition
  NuRepresentativeMass NormalTopCoefficient NuDeformationStatement
  NuDeformationClasses NuDeformationClassesAlgebra
  NuDeformationMassZero DeformationTheoremStatement NuDeformationTheorem
  ExtendedPositivePower BoundaryRectifiabilityLocalReplacement
  BoundaryRectifiabilityBallMass NuBoundaryDensityRadialFilling.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensitySmallFilling.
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
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Ma p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation Rnu p := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation Inu p := (@nu_deformation_in_class R h2 n nu p
  (@nu_integral_classes R h2 n Full hFull nu p)).
Local Notation gamma p := (@deformation_theorem_constant R n p).
Local Notation B a r := (@closed_ball_index R n a r).

(** Source for [nu_boundary_density_zero_mass_gap]: the class of a
    rectifiable point current has modular mass at least one unless
    it vanishes, by the representative equality on p. 430 and the
    point mass gap used in Federer 4.2.15, p. 412. *)
Lemma nu_boundary_density_zero_mass_gap (T : C 0%N) :
  (0 < nu)%N -> Rnu 0%N T -> (Mnu 0%N T < 1)%E -> Cong 0%N T 0.
Proof.
move=> hNu /nu_deformation_rect_class_lift [_ [P [hRP hTP]]] hSmall.
have [S [Q [hSR [hQR eP]]]] :=
  @federer_4_2_26_representative_decomposition R h2 n 0%N
    Full hFull nu hNu P hRP.
have hQS := rectifiable_current_is_integral_flat hQR.
have hSmallP : (Mnu 0%N P < 1)%E
  by rewrite -(federer_4_2_26_mass_congruence hTP).
have ePS : Cong 0%N P S.
  have [K hK] := hQS; exists K.
  rewrite eP addrAC subrr add0r scaler_nat.
  exact: nu_flat_size_multiple hK.
have hMassGeneric (hU : forall x, Full x -> norm_domain_interior NX Full x)
    (Y : @current_space R h2 n Full hU 0%N) :
  @nu_representative R h2 n Full hU nu 0%N Y ->
  @nu_mass R h2 n Full hU nu 0%N Y = @CurrentMass.value R h2 n 0%N Full hU Y.
  move: Y; have -> : hU = @normal_top_base_interior R n := Prop_irrelevance _ _.
  move=> Y hY.
  exact: (@federer_4_2_26_representative_mass R h2 n 0%N nu Y hNu hY).
have eS0 := hMassGeneric hFull S hSR.
have hS : (Ma 0%N S < 1)%E.
  by rewrite -eS0 -(federer_4_2_26_mass_congruence ePS).
have [K hK] := (@rectifiable_zero_polyhedral_union_iff
  R h2 n Full hFull S).1 hSR.1.
have eS : S = 0 := integral_polyhedral_zero_mass_gap hK hS.
have hT0 := nu_congruent_trans hTP ePS.
by rewrite eS in hT0.
Qed.

(** Source for [nu_boundary_density_small_boundary_filling]:
    use the genuine modular isoperimetric theorem in the step
    of Federer 4.2.15, p. 412, lines 5--9. *)
Lemma nu_boundary_density_small_boundary_filling j (Q : C j.+1) a r y :
  (0 < nu)%N -> 0 < r -> 0 <= y -> gif j.+1 Q ->
  spt j.+1 Q `<=` smooth_compact_carrier (B a r) ->
  Rnu j (bd j Q) ->
  (Mnu j (bd j Q) <= ((4 * (gamma j + 1))^-1 * y ^+ j)%:E)%E ->
  exists S : C j.+1, gif j.+1 S /\ Cong j (bd j S) (bd j Q) /\
    (Mnu j.+1 S <= (y ^+ j.+1 / 4)%:E)%E /\
    spt j.+1 S `<=` smooth_compact_carrier (B a r).
Proof.
move=> hNu hr hy.
case: j Q => [|j] Q hQ hQS hBR hBM.
  have hg : 0 <= gamma 0%N by rewrite /deformation_theorem_constant
    mulr_ge0 ?exprn_ge0 ?ler0n.
  have h4 : 0 < 4 * (gamma 0%N + 1) by lra.
  have hSmall : (Mnu 0%N (bd 0%N Q) < 1)%E.
    apply: le_lt_trans hBM _.
    by rewrite expr0 mulr1 lte_fin invf_lt1 //; lra.
  have hZ := nu_boundary_density_zero_mass_gap hNu hBR hSmall.
  exists 0; split.
    by exists (B a r); exact: integral_flat_current_zero_supported.
  split.
    rewrite linear0; exact: nu_congruent_sym hZ.
  split.
    by rewrite nu_deformation_zero_mass lee_fin divr_ge0 ?exprn_ge0.
  exact: current_support_zero_subset.
have hg : 0 <= gamma j.+1 by rewrite /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have hInt : Inu j.+1 (bd j.+1 Q).
  apply/nu_deformation_integral_class_positive; split; first exact hBR.
  rewrite current_boundary_squared.
  apply: nu_deformation_rect_class_of_rectifiable.
  exists (B a r); exact: rectifiable_current_zero.
have hCycle : Cong j (bd j (bd j.+1 Q)) 0.
  rewrite current_boundary_squared; exact: nu_deformation_congruent_refl.
have [S [hS [hSB hPow]]] := @federer_4_2_26_isoperimetric
  R h2 n nu j.+1 hNu (bd j.+1 Q) hInt hCycle.
have hfac : gamma j.+1 * (4 * (gamma j.+1 + 1))^-1 <= 4^-1.
  rewrite invfM mulrCA -[Z in _ <= Z]mulr1.
  apply: ler_wpM2l; first by rewrite invr_ge0.
  by rewrite ler_pdivrMr; lra.
have hCoef : (0 <= (gamma j.+1)%:E)%E by rewrite lee_fin.
have hRHS : ((gamma j.+1)%:E * Mnu j.+1 (bd j.+1 Q) <=
    (y ^+ j.+1 / 4)%:E)%E.
  apply: le_trans (lee_wpmul2l hCoef hBM) _.
  rewrite -EFinM lee_fin mulrA.
  have hFacY := ler_wpM2r (exprn_ge0 j.+1 hy) hfac.
  by rewrite [4^-1 * y ^+ j.+1]mulrC in hFacY.
have hPow' := le_trans hPow hRHS.
have hS0 := @nu_mass_ge0 R h2 n Full hFull nu j.+2 S.
have hs : (Mnu j.+2 S <= (y ^+ j.+2 / 4)%:E)%E.
  case eMS : (Mnu j.+2 S) hPow' hS0=> [s| |]; last first.
    by move=> _; rewrite leeNy_eq.
  - by rewrite /= leye_eq.
  rewrite /= !lee_fin=> hPow' hS0.
  exact: (isoperimetric_power_bound hS0 hy hPow').
have hSF := @nu_deformation_in_class_flat R h2 n nu j.+2 _ S hS.
have hBF := nu_global_boundary_integral_flat hQ.
have hSupport : spt j.+1 (bd j.+1 Q) `<=` smooth_compact_carrier (B a r).
  by move=> x hx; apply: hQS; exact: current_boundary_support_subset hx.
have [P [hPF [hPB [hPM hPS]]]] := @nu_boundary_density_radial_filling R h2 n
  nu a r hr j.+1 S (bd j.+1 Q) hSF hBF hSB hSupport.
by exists P; do 3!split=> //; exact: le_trans hPM hs.
Qed.
End NuBoundaryDensitySmallFilling.
