(** Federer (1969), 4.2.20, p. 417, with modular
    classes, normal mass and supports as on p. 432.
    Straighten the boundary first, then straighten the
    corrected image and compose the two diffeomorphisms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition CurrentSpaces
  CurrentBoundary CurrentBoundarySquared CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzComposition
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion NuRepresentativeDefinition
  FlatChainsModNuCongruence FlatChainsModNuNormalMass FlatChainsModNuMass
  FlatChainsModNuSlice FlatChainsModNuSliceLimit FlatChainsModNuPolyhedral
  FlatChainsModNuSplit
  NuDeformationStatement NuDeformationClasses NuDeformationClassesAlgebra
  NuDeformationMassZero EuclideanClosedSupportTube IntegralApproximationTheorem
  NuStraighteningStatement NuStraighteningSupport NuApproximationStatement
  NuApproximationZero NuApproximationCompositionGeometry
  NuApproximationMassError
  NuApproximationPush NuBoundaryChartPush NuClosureConsequences.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationTwoSteps.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Hypothesis hNu : (0 < nu)%N.
Hypothesis hStraight : @nu_straightening_positive_statement R h2 n nu.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation IF m := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Flat m := (@is_flat_current R h2 n m Full hFull).
Local Notation Cong m := (@nu_congruent R h2 n Full hFull nu m).
Local Notation spt m := (@current_support R h2 n Full hFull m).
Local Notation sup m := (@nu_support R h2 n Full hFull nu m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation Nnu m := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation InClass m := (@nu_deformation_in_class R h2 n nu m).
Local Notation PolyMod m :=
  (InClass m (@nu_polyhedral_classes R h2 n Full hFull nu m)).
Local Notation IntMod m :=
  (InClass m (@nu_integral_classes R h2 n Full hFull nu m)).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation im := (fun (_ : X) (_ : True) => I).
Local Notation Push m f hf T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f im hf T hT).
Local Notation CS m d T P S f g :=
  (@nu_straightening_conclusions R h2 n nu m d T P S f g).

(** Source for [nu_approximation_boundary_straightening]:
    first use of 4.2.19 at the boundary, in the proof of
    4.2.20, p. 417, taken modulo nu on p. 432. *)
Local Lemma nu_approximation_boundary_straightening j (T : C j.+1) d :
  IntMod j.+1 T -> 0 < d ->
  exists P S f g, CS j d (bd j T) P S f g.
Proof.
move=> hI hd.
have hBI := @nu_deformation_integral_class_boundary R h2 n nu j T hI.
clear hI.
case: j T hBI => [|j] T hBI.
  exists (bd 0%N T), 0, id, id.
  exact: (@nu_straightening_zero R h2 n nu (bd 0%N T) d hBI hd).
apply: (@hStraight j (bd j.+1 T) d hBI _ hd).
rewrite current_boundary_squared.
apply/nu_deformation_poly_class_lift; split.
  exists (@smooth_compact_empty R X NX hNX Full).
  exact: integral_flat_current_zero_supported.
exists 0; split; first exact: integral_polyhedral_union_zero.
exact: nu_deformation_congruent_refl.
Qed.

(** Source for [federer_4_2_26_approximation_of_straightening]:
    the two-step proof of (4.2.20)^nu, Federer 4.2.26,
    p. 432, and 4.2.20, p. 417, in positive degree. *)
Theorem federer_4_2_26_approximation_of_straightening j (T : C j.+1) eps :
  IntMod j.+1 T -> 0 < eps -> exists P f g,
    @nu_approximation_conclusions R h2 n nu j.+1 eps T P f g.
Proof.
move=> hT heps.
have [d [hd hdError hdLip hdDouble]] := integral_approximation_parameter j heps.
have hdRadius : d+d <= eps by lra.
have hL0 : 1 <= 1+d by lra.
have hL1 : 0 <= 1+d := le_trans ler01 hL0.
have hPower : 0 <= (1+d)^+j.+1 := exprn_ge0 _ hL1.
have [hTI hTN] := (@federer_4_2_26_integral_class_finite_normal_mass
  R h2 n nu hNu j.+1 T).1 hT.
have hTF := integral_flat_current_is_flat hTI.
have hBTI := nu_global_boundary_integral_flat hTI.
have hBTF := integral_flat_current_is_flat hBTI.
have hMT : (Mnu j.+1 T < +oo)%E.
  have hB := @nu_mass_ge0 R h2 n Full hFull nu j (bd j T).
  exact: (le_lt_trans (leeDl _ hB) hTN).
have [P1 [S1 [g1 [k1 h1]]]] := nu_approximation_boundary_straightening hT hd.
have hGeo1 := @nu_straightening_geometry R h2 n nu j d (bd j T) P1 S1 g1 k1 h1.
have hLipschitz1 : @is_metric_lipschitz_bound R XT XT Full g1 (1+d).
  split=> // x y _ _; rewrite !real_norm_metric_distanceE.
  exact (@nu_approximation_forward_bound R n (sup j (bd j T)) d g1 k1 hGeo1 x
  y).
pose hL1g := metric_lipschitz_is_local (metric_lipschitz_of_bound hLipschitz1).
pose T1 := Push j.+1 g1 hL1g T hTF.
pose T2 := T1 - S1.
have hT1I := @nu_boundary_chart_push_integral_flat R h2 n n g1 hL1g j.+1
  T hTF hTI.
have hT1F := integral_flat_current_is_flat hT1I.
have hS1I := nu_deformation_in_class_flat (nu_straightening_integral h1).
have hS1F := integral_flat_current_is_flat hS1I.
have hT2IF := nu_gif_sub hT1I hS1I.
have hT2F := integral_flat_current_is_flat hT2IF.
have eB2 : bd j T2 = bd j T1 - bd j S1 by rewrite /T2 linearB.
have hT1N : (Nnu j.+1 T1 < +oo)%E.
  apply: le_lt_trans (@nu_approximation_push_normal_mass R h2 n nu g1 hL1g
    (1+d) hLipschitz1 j.+1 T hTF hL0 hTI) _.
  by apply: lte_mul_pinfty=> //; rewrite lee_fin.
have hS1N := lt_trans (nu_straightening_error h1) (ltry d).
have hT2N : (Nnu j.+1 T2 < +oo)%E.
  have finite_components (P : C j.+1) : (Nnu j.+1 P < +oo)%E ->
      (Mnu j.+1 P < +oo)%E /\ (Mnu j (bd j P) < +oo)%E.
    move=> hPN; split.
    - have hB := @nu_mass_ge0 R h2 n Full hFull nu j (bd j P).
      exact: (le_lt_trans (leeDl _ hB) hPN).
    exact: le_lt_trans (leeDr _ (@nu_mass_ge0 R h2 n Full hFull nu j.+1 P)) hPN.
  have [hT1M hT1BM] := finite_components T1 hT1N.
  have [hS1M hS1BM] := finite_components S1 hS1N.
  rewrite /nu_normal_mass eB2 /T2.
  apply: lte_add_pinfty.
  - exact: nu_mass_sub_finite hT1I hS1I hT1M hS1M.
  exact: nu_mass_sub_finite (nu_global_boundary_integral_flat hT1I)
    (nu_global_boundary_integral_flat hS1I) hT1BM hS1BM.
have hT2I := (@federer_4_2_26_integral_class_finite_normal_mass
  R h2 n nu hNu j.+1 T2).2 (conj hT2IF hT2N).
have hB1 := @nu_straightening_decomposition R h2 n nu j d (bd j T) P1 S1 g1 k1
  h1 hL1g hBTF.
have eB : bd j T1 = Push j g1 hL1g (bd j T) hBTF :=
  @current_flat_lipschitz_pushforward_boundary R h2 n n j Full Full
    hFull hFull g1 im hL1g T hTF hBTF.
rewrite -eB in hB1.
have hB2 := @nu_congruent_sub R h2 n Full hFull nu j (bd j T1) (P1 + bd j S1)
  (bd j S1) (bd j S1) hB1
  (@nu_deformation_congruent_refl R h2 n Full hFull nu j (bd j S1)).
rewrite addrK -eB2 in hB2.
have hT2P : PolyMod j (bd j T2).
  exact: (@nu_deformation_in_class_congruent R h2 n nu j
    (@nu_polyhedral_classes R h2 n Full hFull nu j) _ _
    (nu_global_boundary_integral_flat hT2IF)
    (nu_deformation_in_class_flat (nu_straightening_polyhedral h1)) hB2).2
    (nu_straightening_polyhedral h1).
have [P2 [S2 [g2 [k2 h2C]]]] := @hStraight j T2 d hT2I hT2P hd.
have hGeo2 := @nu_straightening_geometry R h2 n nu j.+1 d T2 P2 S2 g2 k2 h2C.
have hLipschitz2 : @is_metric_lipschitz_bound R XT XT Full g2 (1+d).
  split=> // x y _ _; rewrite !real_norm_metric_distanceE.
  exact (@nu_approximation_forward_bound R n (sup j.+1 T2) d g2 k2 hGeo2 x y).
pose hL2g := metric_lipschitz_is_local (metric_lipschitz_of_bound hLipschitz2).
have hT2Sup : sup j.+1 T2 `<=` tube (sup j.+1 T) d.
  have [W [hW [hTW [_ hWS]]]] :=
    @federer_4_2_26_finite_mass_representative R h2 n nu hNu j.+1 T hTI hMT.
  have hWF := (rectifiable_current_is_flat_finite_mass hW.1).1.
  move=> x hx.
  have [hX|hX] := @nu_straightening_support_sub R h2 n nu j.+1 T1 S1 x hx.
  - have hPush := @nu_approximation_push_carrier R h2 n nu g1 hL1g
      j.+1 T W hTF hWF hTI (rectifiable_current_is_integral_flat hW.1) hTW.
    have [y hy <-] := hPush x hX.
    apply: (@integral_approximation_image_tube R n g1 d
      (nu_approximation_displacement hGeo1)
      (sup j.+1 T)).
    by exists y; first exact: hWS y hy.
  have hSptS := @nu_straightening_support R h2 n nu j d (bd j T) P1 S1 g1 k1
    h1 x (or_intror hX).
  exact (@euclidean_closed_support_tube_mono R n (sup j (bd j T)) (sup j.+1 T)
    d d (@nu_straightening_support_boundary R h2 n nu j T) (lexx d) x hSptS).
exists P2, (fun x => g2 (g1 x)), (fun x => k1 (k2 x)); constructor.
- exact: nu_straightening_polyhedral h2C.
- move=> x hx.
  have hX := @nu_straightening_support R h2 n nu j.+1 d T2 P2 S2 g2 k2
    h2C x (or_introl hx).
  apply: (@euclidean_closed_support_tube_mono R n (sup j.+1 T) (sup j.+1 T)
    (d+d) eps (fun _ hx => hx) hdRadius x).
  apply: (@euclidean_closed_support_tube_nested R n (sup j.+1 T) d d x).
  exact (@euclidean_closed_support_tube_mono R n (sup j.+1 T2) _ d d
    hT2Sup (lexx d) x hX).
- exact: nu_approximation_composition_geometry hd hdLip hdRadius
    (@nu_straightening_support_boundary R h2 n nu j T) hT2Sup
    hGeo1 hGeo2.
move=> hG hFT.
pose Y := Push j.+1 g2 hL2g S1 hS1F.
pose Z := Push j.+1 g2 hL2g T1 hT1F.
have eComp : Push j.+1 (fun x => g2 (g1 x)) hG T hFT = Z.
  have -> : hFT = hTF := Prop_irrelevance _ _.
  have e := @current_flat_lipschitz_pushforward_composition R h2 n n n j.+1
    Full Full Full hFull hFull hFull g1 g2 im im hL1g hL2g T hTF.
  pose hLocal := @metric_local_lipschitz_composition R XT XT XT
    Full Full g1 g2 im hL1g hL2g.
  have -> : hG = hLocal := Prop_irrelevance _ _.
  rewrite /Z /T1 /hLocal.
  apply: eq_trans e _.
  exact: current_flat_lipschitz_pushforward_proof_independent.
rewrite eComp.
have eD : Push j.+1 g2 hL2g T2 hT2F = Z - Y.
  exact: (@current_flat_lipschitz_pushforward_subtract R h2 n n j.+1 Full
    Full hFull hFull g2 im hL2g T1 S1 hT1F hS1F hT2F).
have hC2 := @nu_straightening_decomposition R h2 n nu j.+1 d T2 P2 S2 g2 k2
  h2C hL2g hT2F.
rewrite eD in hC2.
have hCZ := @nu_deformation_congruent_add R h2 n Full hFull nu j.+1
  (Z-Y) (P2 + bd j.+1 S2) Y Y hC2 (@nu_deformation_congruent_refl
    R h2 n Full hFull nu j.+1 Y).
rewrite subrK in hCZ.
have hError := @nu_congruent_sub R h2 n Full hFull nu j.+1 P2 P2
  Z (P2 + bd j.+1 S2 + Y)
  (@nu_deformation_congruent_refl R h2 n Full hFull nu j.+1 P2) hCZ.
have eErr : P2 - (P2 + bd j.+1 S2 + Y) = -(Y + bd j.+1 S2).
  by rewrite -addrA opprD addrA subrr add0r addrC.
rewrite eErr in hError.
have hYI := @nu_boundary_chart_push_integral_flat R h2 n n g2 hL2g j.+1
  S1 hS1F hS1I.
have hS2I := nu_deformation_in_class_flat (nu_straightening_integral h2C).
have hNE := @nu_approximation_normal_mass_error R h2 n nu j _ Y S2
  hYI hS2I hError.
apply: le_trans hNE _.
have hYM := @nu_approximation_push_normal_mass R h2 n nu g2 hL2g (1+d)
  hLipschitz2 j.+1 S1 hS1F hL0 hS1I.
apply: le_trans (leeD hYM (ltW (nu_straightening_error h2C))) _.
have hPos : (0 <= ((1+d)^+j.+1)%:E)%E by rewrite lee_fin.
have hPushError := lee_wpmul2l hPos (ltW (nu_straightening_error h1)).
apply: le_trans (leeD hPushError (lexx _)) _.
by rewrite -EFinM -EFinD lee_fin.
Qed.
End NuApproximationTwoSteps.
