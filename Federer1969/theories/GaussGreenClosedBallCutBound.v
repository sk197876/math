(** Federer (1969), 4.5.6, pp. 478–479. The mass of a closed-ball
    truncation's boundary is bounded by the old boundary in the
    ball plus the slice term given by the upper shell slope. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  CurrentSpaces CurrentDomain CurrentBoundary NormalCurrentsUP
  CurrentMassSealed NormalisedCurrentSealed CurrentVariationSubadditive
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP CurrentSliceMass
  CurrentSliceMassLimit
  BoundaryRectifiabilityBallSlice MetricLocalLipschitzContinuity LipschitzBasic
  LipschitzConstant PositiveRadiusLimits PositiveRadiusLimitBounds
  ExtendedSupremumUP ExtendedRealBounds MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenClosedBallCutBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation TSpace k := (@current_space R h2 n F hF k).
Local Notation M k := (@CurrentMass.value R h2 n k F hF).
Local Notation Bd := (@current_boundary R h2 n j F hF).
Local Notation mu k T hT := (@NormalisedCurrent.measure R h2 n k F hF T hT).
Variable T : TSpace j.+1.
Hypothesis hT : @is_normal_current R h2 n F hF j.+1 T.
Variable a : X.
Local Notation u := (@ball_distance R n a).
Local Notation hu := (@ball_distance_continuous R n a).
Local Notation hLip := (@ball_distance_lipschitz R n a).
Local Notation Q r := (@ball_restriction R h2 n j.+1 T hT.1.1 a r).
Local Notation B r := (@current_slice_closed_sublevel R n F u r).
Local Notation G := (mu j (Bd T) hT.1.2).
Local Notation Gamma := (mu j.+1 T hT.1.1).

(** Source for [gauss_green_closed_ball_cut_boundary_mass]: the
    boundary of the closed-ball cut is controlled by the original
    boundary measure and the 4.2.1 slice mass. The estimate applies
    with a common constant for a family of blow-ups in 4.5.6. *)
Lemma gauss_green_closed_ball_cut_boundary_mass (r p b : R) :
  0 <= p ->
  (forall h : R, 0 < h < 1 ->
    (Gamma (@current_slice_band R n F u r h) <= (p*h)%:E)%E) ->
  (G (B r) <= b%:E)%E ->
  (M j (Bd (Q r)) <= (p+b)%:E)%E.
Proof.
move=> hp hShell hBorder.
pose f h := (Gamma (@current_slice_band R n F u r h) / h%:E)%E.
have hLimit : (positive_radius_lower_limit f <= p%:E)%E.
  apply: extended_real_sup_least => y [d [hd ->]].
  pose h := Num.min d 1 / 2.
  have hMin : 0 < Num.min d 1 by rewrite lt_min hd ltr01.
  have hPos : 0 < h by rewrite /h; lra.
  have hLt : h < Num.min d 1 by rewrite /h; lra.
  have hd' : h < d by apply: lt_le_trans hLt _; rewrite ge_min lexx.
  have h1 : h < 1 by apply: lt_le_trans hLt _; rewrite ge_min lexx orbT.
  have hValue : positive_radius_values f d (f h).
    by exists h; split; [apply/andP; split|].
  apply: le_trans (extended_real_inf_lower hValue) _.
  rewrite /f inver ?(gt_eqF hPos) // (lee_pdivrMr _ _ hPos) -EFinM.
  apply: hShell; by apply/andP; split.
pose Slice := @current_slice_plus R h2 n j F hF u hu T hT.1.1 hT.1.2 r.
have eh : hu = metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local hLip) by exact: Prop_irrelevance.
have hSlice : (M j Slice <= p%:E)%E.
  rewrite /Slice eh.
  apply: le_trans (@current_slice_mass_liminf R h2 n j F hF u hLip T hT r) _.
  have hL := metric_lipschitz_constant_nonnegative hLip.
  have hL' : (0 <= (metric_lipschitz_constant hLip)%:E)%E by rewrite lee_fin.
  have hp' : (0 <= p%:E)%E by rewrite lee_fin.
  apply: le_trans (lee_wpmul2l hL' hLimit) _.
  exact: extended_scale_le_one hL (ball_distance_lipschitz_constant a) hp'.
pose dCut := @current_measurable_restriction R h2 n j F hF (Bd T) hT.1.2 (B r)
  (@current_slice_closed_sublevel_measurable R h2 n F hF u hu j (Bd T) hT.1.2
    r).
have hDCut : (M j dCut <= b%:E)%E.
  by rewrite /dCut current_measurable_restriction_mass.
have eBd : Bd (Q r) = Slice + dCut.
  rewrite /Slice current_slice_plus_closed_sublevel_form /ball_restriction
    /dCut.
  by rewrite subrK.
rewrite eBd EFinD.
exact: le_trans (current_mass_subadditive _ _) (leeD hSlice hDCut).
Qed.
End GaussGreenClosedBallCutBound.
