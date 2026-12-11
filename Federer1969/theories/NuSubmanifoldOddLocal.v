(** Federer (1969), 4.2.26, pp. 430, 432. Two balanced
    representatives of the same modular germ agree in an
    ordinary germ when their modulus is odd. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import HilbertFormCompactness
  IntegralCurrentUnionInclusions
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  MetricOpenShrinking MetricClosedBalls
  CurrentSpaces CurrentMassSealed CurrentMassFiniteAlgebra
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentSupportExtensionality CurrentWholeSupportClosed
  CurrentSupportLinearUnion
  IntegralCurrentClassesUP IntegralCurrentInclusions
  FlatChainsModNuCongruence FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuSlice FlatChainsModNuSliceLimit
  NuDeformationMassZero
  BoundaryRectifiabilityBallSlice NormalTopCoefficient
  NuRepresentativeDefinition NuRepresentativeDecomposition
  NuRepresentativePlaneRestriction NuClosureRepresentativeIndex
  NuSubmanifoldClosedBallCut NuSubmanifoldModularSupportLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldOddLocal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n F hF m).
Local Notation M := (@CurrentMass.value R h2 n m F hF).
Local Notation Mnu := (@nu_mass R h2 n F hF nu m).
Local Notation Rect := (@is_rectifiable_current R h2 n F hF m).
Local Notation Balanced := (@nu_representative R h2 n F hF nu m).
Local Notation Cong := (@nu_congruent R h2 n F hF nu m).
Local Notation Spt := (@current_support R h2 n F hF m).
Local Notation SptNu := (@nu_support R h2 n F hF nu m).
(** Source for [nu_submanifold_own_balanced_support]:
    A balanced representative's original support is its modular
    support, by 4.2.26, pp. 425, 430. *)
Lemma nu_submanifold_own_balanced_support
    (h : forall x, F x -> norm_domain_interior NX F x)
    (P : @current_space R h2 n F h m) :
  (0 < nu)%N -> @nu_representative R h2 n F h nu m P ->
  @current_support R h2 n F h m P `<=` @nu_support R h2 n F h nu m P.
Proof.
have eh : h = (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x) := Prop_irrelevance _ _.
subst h; move=> hNu hPB.
have hPI := rectifiable_current_is_integral_flat hPB.1.
have hPM := (rectifiable_current_is_flat_finite_mass hPB.1).2.
have hPMnu : (@nu_mass R h2 n F _ nu m P < +oo)%E.
  have [J hJ] := hPB.1.
  exact: le_lt_trans (@nu_mass_le_rect_mass R h2 n F _ nu J m P hJ) hPM.
exact: (nu_closure_balanced_support_subset hNu hPI hPMnu hPB
  (@nu_deformation_congruent_refl R h2 n F _ nu m P)).
Qed.

Hypothesis hUnique : forall T S : C,
  Balanced T -> Balanced S -> Cong T S -> T = S.

(** Source for [nu_submanifold_odd_local_unique]: apply the uniqueness
    on p. 432 inside a closed ball on which the difference is a
    literal multiple, using the balancing decomposition on p. 430. *)
Theorem nu_submanifold_odd_local_unique (T S : C) (a : X) :
  (0 < nu)%N -> Balanced T -> Balanced S ->
  ~ SptNu (T - S) a -> ~ Spt (T - S) a.
Proof.
move=> hNu hTB hSB hOff.
pose D := T - S.
have hDR : Rect D := nu_flat_global_rect_sub hTB.1 hSB.1.
have [P [Q [hPB [hQR eD]]]] :=
  @federer_4_2_26_representative_decomposition R h2 n m F hF nu hNu D hDR.
have eDN : D = P + Q *+ nu by rewrite -scaler_nat.
have hDP : Cong D P.
  have [J hJ] := hQR.
  exists J; rewrite eDN addrAC subrr add0r.
  apply: nu_flat_size_multiple.
  exact: rectifiable_current_is_integral_flat_supported hJ.
have hPM := (rectifiable_current_is_flat_finite_mass hPB.1).2.
have hSupP := @nu_submanifold_own_balanced_support hF P hNu hPB.
have hPOff : ~ Spt P a.
  move=> hPa; apply: hOff.
  rewrite (@nu_submanifold_modular_support_congruent R h2 n nu m F hF
    D P hDP).
  exact: hSupP a hPa.
have hOpen := closed_openC (@current_whole_support_closed R h2 n m hF P).
have [r [hr hB]] := @metric_open_contains_closed_ball R XT
  (~` Spt P) a hOpen hPOff.
pose B := [set x : XT | ball_distance a x <= r].
pose hBr := @nu_submanifold_closed_ball_closed R n a r.
pose cut (V : C) (hV : @is_integration_representable_current R h2 n m F hF V) :=
  @nu_closed_restriction R h2 n m V hV B hBr.
have hPR := current_finite_mass_representation hPM.
have hP0 : cut P hPR = 0.
  apply: (@current_empty_support_iff_zero R h2 n m F hF _).1.
  apply: (@nu_submanifold_ball_cut_support R h2 n m a r P hPR set0
    closed0) => x [hxL hxP].
  apply: (hB x _ hxP).
  change (NX (a - x) <= r).
  by rewrite (@real_seminorm_subtract R X NX hNX.1 a x).
have hTM := (rectifiable_current_is_flat_finite_mass hTB.1).2.
have hSM := (rectifiable_current_is_flat_finite_mass hSB.1).2.
have hQM := (rectifiable_current_is_flat_finite_mass hQR).2.
have hQnM := @nu_flat_natmul_finite R h2 n F hF m Q nu hQM.
have hDM := (rectifiable_current_is_flat_finite_mass hDR).2.
have hSumM : (M (D + S) < +oo)%E by rewrite /D subrK.
have hPnM : (M (P + Q *+ nu) < +oo)%E by rewrite -eDN.
pose hTR := current_finite_mass_representation hTM.
pose hSR := current_finite_mass_representation hSM.
pose hQR' := current_finite_mass_representation hQM.
pose hQnR := current_finite_mass_representation hQnM.
pose hDR' := current_finite_mass_representation hDM.
pose hSumR := current_finite_mass_representation hSumM.
pose hPnR := current_finite_mass_representation hPnM.
have eCut : cut T hTR - cut S hSR = cut Q hQR' *+ nu.
  have e1 := @nu_submanifold_ball_cut_add R h2 n m a r D S
    hDR' hSR hSumR hDM hSM hSumM.
  have e2 := @nu_submanifold_ball_cut_add R h2 n m a r P (Q *+ nu)
    hPR hQnR hPnR hPM hQnM hPnM.
  change (cut (D + S) hSumR = cut D hDR' + cut S hSR) in e1.
  change (cut (P + Q *+ nu) hPnR = cut P hPR + cut (Q *+ nu) hQnR) in e2.
  move: hSumR e1; rewrite /D subrK=> hSumR e1.
  rewrite (Prop_irrelevance hTR hSumR) e1 addrK.
  move: hPnR e2; rewrite -eDN=> hPnR e2.
  rewrite (Prop_irrelevance hDR' hPnR) e2 hP0 add0r.
  exact: (@nu_submanifold_ball_cut_natmul R h2 n m a r Q nu hQR' hQnR hQM).
have hTC := (@nu_closed_restriction_representative R h2 n m T hTR B hBr
  nu hTB).1.
have hSC := (@nu_closed_restriction_representative R h2 n m S hSR B hBr
  nu hSB).1.
have hC : Cong (cut T hTR) (cut S hSR).
  have [J hJ] := @nu_closed_restriction_rectifiable R h2 n m Q hQR' B hBr hQR.
  exists J; rewrite eCut.
  apply: nu_flat_size_multiple.
  exact: rectifiable_current_is_integral_flat_supported hJ.
have e : cut T hTR = cut S hSR := @hUnique _ _ hTC hSC hC.
have eRem : D = (T - cut T hTR) - (S - cut S hSR)
  by rewrite nu_zmod_swap_sub e subrr oppr0 addr0.
have hCutT := @nu_submanifold_ball_cut_germ R h2 n m a r T hTR.
have hCutS := @nu_submanifold_ball_cut_germ R h2 n m a r S hSR.
have hIn : ball_distance a a < r by rewrite /ball_distance subrr inner_norm0.
move=> hAt.
change (Spt D a) in hAt.
rewrite eRem in hAt.
have hUnion := @current_support_linear_union R h2 n m F hF (-1)
  (S - cut S hSR) (T - cut T hTR).
rewrite scaleN1r addrC in hUnion.
case: (hUnion a hAt)=> hA.
- exact: hCutS a hA hIn.
exact: hCutT a hA hIn.
Qed.
End NuSubmanifoldOddLocal.
