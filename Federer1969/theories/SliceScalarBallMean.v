(** Federer (1969), 4.3.4, pp. 440–441: the centred slice of a
    normal current by a scalar function is the mean of the
    two one-sided slices. The ball contractions converge
    in the original compact-index flat norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanBallVolume
  CurrentDomain CurrentSpaces CurrentBoundary CurrentCoefficientNorms CurrentEvaluation
  CurrentPointEvaluation CurrentDegreeTransport CurrentIntegrationCriterion
  CurrentMassRepresentation CompactRepresentedCurrentMass CurrentMassSealed NormalCurrentBoundary
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  NormalCurrentsUP SmoothCompactSet FlatCurrentsUP FlatCurrentSpaces SmoothTestSpaces
  LinearSubspaceRepresentationUP
  CurrentFlatNorm CurrentFlatFiniteArithmetic CurrentFlatDualSeminormBasic
  CurrentFlatFormSeminormLaws LipschitzUP LipschitzBasic
  CurrentApproximationOpenRestriction
  MapSliceBallForm MapSliceImage MapSliceCurrent MapSliceTopAction MapSliceDefinition MapSliceLimitExtension
  CurrentSliceBandLimits CurrentSlicesUP PositiveRightOrderLimit
  MeasureUP MeasureBasic SliceScalarTrapezoidLimit SliceScalarBallTrapezoid
  SliceScalarHalfBalls SliceScalarReflection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Lemma slice_scalar_left_midpoint (R : realType) (r h : R) :
  r - h + h/2 = r - h/2.
Proof. by field. Qed.

Local Lemma slice_scalar_half_average (R : realType) (h s l t : R) :
  (2 * h)^-1 * (s * (l + t)) =
  (2:R)^-1 * (h^-1 * (s * t) + h^-1 * (s * l)).
Proof. by rewrite invfM; ring. Qed.

Local Lemma slice_scalar_reflected_open_band (R : realType) (r h t : R) :
  (-r < -t < -r+h)%R <-> (r-h < t < r)%R.
Proof. by split=> /andP [hl hu]; apply/andP; split; lra. Qed.

Section SliceScalarBallMean.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation DT d := (@current_test_space R h2 n U hU d).
Local Notation val d := (@current_value R h2 n U hU d).
Local Notation bd d := (@current_boundary R h2 n d U hU).
Local Notation TrC a b H := (@current_degree_transport R h2 n U hU a b H).
Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.
Variable K : smooth_compact_set hNX U.
Hypothesis hTK : @current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.
Variable f : X -> Y.
Hypothesis hf : @is_metric_lipschitz R XT YT setT f.
Local Notation u := (fun x : X => p (f x)).
Local Notation hu := (@slice_scalar_composed_project_continuous R n f hf).
Local Notation hF := (@metric_local_lipschitz_domain_restriction R XT YT setT U
  f (fun _ _ => Logic.I) (metric_lipschitz_is_local hf)).
Local Notation TS := (TrC _ _ (esym (addn1 m)) T).
Local Notation hFlat := (@slice_scalar_original_flat R h2 n m U hU T hN K hTK).
Local Notation hT := hN.1.1.
Local Notation hBT := hN.1.2.
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muB := (@NormalisedCurrent.measure R h2 n m U hU (bd m T) hBT).
Local Notation rep d P hP :=
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n d U hU P hP)).
Local Notation FK := (@current_flat_norm R h2 n m U hU K).
Local Notation Qh a h H := (@slice_scalar_trapezoid_boundary R h2 n m U hU u hu T hN a h H).
Local Notation Plus r := (@current_slice_plus R h2 n m U hU u hu T hT hBT r).
Local Notation Minus r := (@current_slice_minus R h2 n m U hU u hu T hT hBT r).
Local Notation M r := ((2:R)^-1 *: (Plus r + Minus r)).
Local Notation FQ r h := (@map_slice_ball_quotient R h2 n 1 m U hU f hF TS hFlat (e r) h).
Local Notation Band a b := [set x : UT | (a < u (set_val x) < b)%R].

(** Source for [slice_scalar_ball_quotient_average]: the addition and
    division by two in Federer 4.3.4, p. 441, before sending the
    positive width to zero. *)
Lemma slice_scalar_ball_quotient_average r h (hh : 0 < h) :
  FQ r h = (2:R)^-1 *: (Qh r h hh + Qh (r-h) h hh).
Proof.
apply: current_values_extensional=> psi.
pose Q := @map_slice_image R h2 n 1 m U hU f hF TS hFlat psi.
have hQ := @map_slice_image_flat R h2 n 1 m U hU f hF TS hFlat psi.
have hHalves := @slice_scalar_half_ball_action R h2 Q hQ r h hh.
have hR := @slice_scalar_ball_trapezoid R h2 n m U hU T hN K hTK f hf r h hh.
have hL := @slice_scalar_ball_trapezoid R h2 n m U hU T hN K hTK f hf (r-h) h hh.
rewrite (@slice_scalar_left_midpoint R r h) in hL.
pose E := @current_point_evaluation R h2 n m U hU psi.
have hValueAdd (P1 P2 : C m) : val m (P1 + P2) psi = val m P1 psi + val m P2 psi.
  change (E (P1 + P2) = E P1 + E P2); exact: linearD.
pose leftForm := map_slice_ball_form h2 (e (r-h/2)) (h/2).
pose rightForm := map_slice_ball_form h2 (e (r+h/2)) (h/2).
have hRightValue := congr1 (fun P1 : C m => val m P1 psi) hR.
have hLeftValue := congr1 (fun P1 : C m => val m P1 psi) hL.
rewrite current_value_scale (@map_slice_form_contraction_value R h2 n 1 m U hU
  f hF TS hFlat rightForm (map_slice_ball_form_baire h2 _ _) psi)
  /map_slice_functional mul1n -/Q in hRightValue.
rewrite current_value_scale (@map_slice_form_contraction_value R h2 n 1 m U hU
  f hF TS hFlat leftForm (map_slice_ball_form_baire h2 _ _) psi)
  /map_slice_functional mul1n -/Q in hLeftValue.
rewrite map_slice_ball_quotient_value current_value_scale hValueAdd
  -hRightValue -hLeftValue /map_slice_functional mul1n expr1
  euclidean_unit_ball_volume1 -/Q hHalves.
exact: (@slice_scalar_half_average R h).
Qed.

(** Source for [slice_scalar_band_small]: both strict band measures
    used in the one-sided limits of 4.3.4, p. 441, vanish with
    positive width, including at a level carrying an atom. *)
Lemma slice_scalar_band_small r :
  positive_right_extended_order_limit
    (fun h => (muB (Band r (r+h)) + muT (Band r (r+h)))%E) 0%E /\
  positive_right_extended_order_limit
    (fun h => (muB (Band (r-h) r) + muT (Band (r-h) r))%E) 0%E.
Proof.
have hmT := distribution_representation_measure (rep m.+1 T hT).
have hmB := distribution_representation_measure (rep m (bd m T) hBT).
have hN' := @normal_current_boundary R h2 n U hU m T hN.
have ht : (muT setT < +oo)%E.
  rewrite -(@current_represented_mass_total R h2 n m.+1 U hU T hT).
  exact: (@compact_represented_current_finite_mass R h2 n m.+1 U hU T hT hN.2).
have hb : (muB setT < +oo)%E.
  rewrite -(@current_represented_mass_total R h2 n m U hU (bd m T) hBT).
  exact: (@compact_represented_current_finite_mass R h2 n m U hU (bd m T) hBT hN'.2).
have hMeas d (P : C d) hP a b :=
  @slice_scalar_open_band_measurable R h2 n U hU u hu d P hP a b.
split.
  exact: (@current_slice_band_pair_measure_right_zero R UT (fun x => u (set_val x)) r
    muB muT hmB hmT hb ht (fun h => hMeas m (bd m T) hBT r (r+h))
    (fun h => hMeas m.+1 T hT r (r+h))).
pose un := fun x : UT => -u (set_val x).
have hReflect h : [set x : UT | (-r < un x < -r+h)%R] = Band (r-h) r.
  apply/seteqP; split=> x.
  - exact: (@slice_scalar_reflected_open_band R r h (u (set_val x))).1.
  - exact: (@slice_scalar_reflected_open_band R r h (u (set_val x))).2.
have hMeasB h : measure_measurable muB [set x : UT | (-r < un x < -r+h)%R].
  by rewrite hReflect; exact: hMeas m (bd m T) hBT (r-h) r.
have hMeasT h : measure_measurable muT [set x : UT | (-r < un x < -r+h)%R].
  by rewrite hReflect; exact: hMeas m.+1 T hT (r-h) r.
have hLim := @current_slice_band_pair_measure_right_zero R UT un (-r) muB muT
  hmB hmT hb ht hMeasB hMeasT.
apply: (positive_right_extended_order_limit_congr _ hLim)=> h _.
by rewrite hReflect.
Qed.

(** Source for [slice_scalar_ball_flat_limit]: the centred flat limit
    in the display of Federer 4.3.4, p. 441, with the original
    compact index. Both one-sided strip bounds are retained. *)
Theorem slice_scalar_ball_flat_limit r eps : 0 < eps ->
  exists d : R, 0 < d /\ forall h, 0 < h -> h < d -> (FK (FQ r h - M r) < eps%:E)%E.
Proof.
move=> he.
have [hR hL] := slice_scalar_band_small r.
have heE : (0 < eps%:E)%E by rewrite lte_fin.
have [d1 [hd1 hdR]] := hR.2 _ heE.
have [d2 [hd2 hdL]] := hL.2 _ heE.
exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
move=> h hh; rewrite lt_min=> /andP [hh1 hh2].
have hRight := le_lt_trans (@slice_scalar_trapezoid_right_error R h2 n m U hU u hu
  T hN K hTK r h hh) (hdR h hh hh1).
have hLeft := le_lt_trans (@slice_scalar_trapezoid_left_error R h2 n m U hU u hu
  T hN K hTK r h hh) (hdL h hh hh2).
pose A := Qh r h hh - Plus r.
pose B := Qh (r-h) h hh - Minus r.
have hBound := @current_flat_finite_triangle R h2 n m U hU K A B
  (lt_trans hRight (ltry eps)) (lt_trans hLeft (ltry eps)).
have hSum : (FK (A+B) < (eps+eps)%:E)%E.
  by apply: le_lt_trans hBound _; rewrite EFinD; exact: lteD hRight hLeft.
have hFinite := lt_trans hSum (ltry (eps+eps)).
have hEq : FQ r h - M r = (2:R)^-1 *: (A+B).
  rewrite slice_scalar_ball_quotient_average -scalerBr /A /B.
  by rewrite !opprD addrACA.
rewrite hEq (current_flat_finite_scale _ hFinite) ger0_norm; last by rewrite invr_ge0 ler0n.
have [c [_ hC]] := @current_flat_dual_finite_value R h2 n m U hU K
  (val m (A+B)) hFinite.
change (FK (A+B)=c%:E) in hC.
rewrite hC in hSum *.
have hSumReal : c < eps+eps by move: hSum; rewrite lte_fin.
rewrite -EFinM lte_fin mulrC ltr_pdivrMr ?ltr0n //.
by rewrite mulr_natr mulr2n.
Qed.

(** Source for [federer_4_3_4_flat_mean_exists]: at every scalar
    level r, Federer 4.3.4, pp. 440–441, the defining weak limit of
    4.3.1 exists and is the mean of the two one-sided slices,
    which belongs to the original compact flat space. *)
Theorem federer_4_3_4_flat_mean_exists r :
  @is_map_slice_at R h2 n 1 m U hU f hF TS hFlat (e r) (M r) /\
  @is_flat_current_supported_in R h2 n m U hU K (M r).
Proof.
split; last first.
  pose A := @slice_scalar_mean_lift R h2 n m U hU u hu T hN K hTK r.
  rewrite -(@slice_scalar_mean_lift_inclusion R h2 n m U hU u hu T hN K hTK r).
  exact: (subspace_representation_member (@flat_current_space_laws R h2 n m U hU K) A).
move=> psi eps he.
pose Flat := @current_flat_test_seminorm R h2 n m U hU K.
have hPhi : 0 <= Flat psi := real_seminorm_nonnegative
  (@current_flat_test_is_seminorm R h2 n m U hU K) psi.
pose eta := eps/(Flat psi+1).
have hDenPos : 0 < Flat psi + 1.
  have hLe : (1:R) <= Flat psi + 1 by rewrite lerDr.
  exact: lt_le_trans ltr01 hLe.
have heta : 0 < eta := divr_gt0 he hDenPos.
have [d [hd hD]] := slice_scalar_ball_flat_limit r heta.
exists d; split=> // h hh hhd.
have hSmall := hD h hh hhd.
pose E := @current_point_evaluation R h2 n m U hU psi.
pose Z := FQ r h - M r.
have hFinite : (FK Z< +oo)%E := lt_trans hSmall (ltry eta).
have [c [hc hVal]] := @current_flat_dual_finite_value R h2 n m U hU K (val m Z) hFinite.
have hC : c<eta by move: hSmall; rewrite /Z /current_flat_norm hVal lte_fin.
have hExp : c * Flat psi < eps.
  apply: le_lt_trans (ler_wpM2r hPhi (ltW hC)) _.
  have hStrict : eta * Flat psi < eta*(Flat psi+1).
    by rewrite (ltr_pM2l heta) ltrDl ltr01.
  have hDen : Flat psi + 1 != 0 := lt0r_neq0 hDenPos.
  by rewrite /eta (divfK hDen) in hStrict.
have hTest := @current_flat_dual_finite_bound R h2 n m U hU K (val m Z) c hVal psi.
change (`|E (FQ r h)-E (M r)|<eps).
rewrite -linearB.
exact: le_lt_trans hTest hExp.
Qed.

(** Source for [federer_4_3_4_flat_mean]: the identity in
    Federer 4.3.4, p. 440, for all scalar levels. *)
Theorem federer_4_3_4_flat_mean r :
  @map_slice R h2 n 1 m U hU f hF TS hFlat (e r) = M r.
Proof. exact: (map_slice_at_eq (federer_4_3_4_flat_mean_exists r).1). Qed.
End SliceScalarBallMean.
