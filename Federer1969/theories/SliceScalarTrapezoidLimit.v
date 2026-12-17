(** Federer (1969), 4.3.4, p. 441: the two one-sided flat limits of
    the boundary of the trapezoid contraction, by the estimates of
    4.2.1, pp. 395–396. The two errors are measured on open strips. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormMetricScaleContinuity NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingZero CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentBoundary CurrentMassRepresentation
  CurrentIntegrationCriterion CurrentMeasurableMultiplierUP CurrentMeasurableProducts
  CurrentCharacteristicContraction CurrentMeasurableRestriction NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CompactRepresentedCurrentMass
  NormalCurrentsUP NormalCurrentBoundary SmoothCompactSet
  FlatCurrentsUP CurrentFlatNorm CurrentSlicesUP CurrentSliceMass
  CurrentSliceRadiusMass CurrentSliceFlatError CurrentSliceBandLimits
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureUP
  MeasureBasic MeasureFiniteClosure PositiveRightOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarTrapezoidLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation hN0 := (@current_form_comass_real_norm R h2 n 0%N).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Variable T : C m.+1.
Hypothesis hNormal : @is_normal_current R h2 n U hU m.+1 T.
Local Notation hT := hNormal.1.1.
Local Notation bd := (@current_boundary R h2 n m U hU).
Local Notation hB := hNormal.1.2.
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muB := (@NormalisedCurrent.measure R h2 n m U hU (bd T) hB).
Local Notation rep d P hP :=
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n d U hU P hP)).
Local Notation Plus r := (@current_slice_plus R h2 n m U hU u hu T hT hB r).
Local Notation Minus r := (@current_slice_minus R h2 n m U hU u hu T hT hB r).
Local Notation ramp a h := (fun x : UT => current_slice_trapezoid h a (u (set_val x))).
Local Notation Q w hBT hTT :=
  (@current_slice_radial_Q R h2 n m U hU T hT hB w hBT hTT).
Local Notation chi A := (@CharacteristicFunction.value R UT A).
Local Notation zf w := (fun x : UT => @zero_form R X R^o (w x)).
Local Notation band a b := [set x : UT | (a < u (set_val x) < b)%R].

(** Source for [slice_scalar_trapezoid_summable]: the continuous composed
    coefficient of 4.3.4, p. 441, is locally summable for both variation
    measures. The original variation is that of 4.1.5. *)
Lemma slice_scalar_trapezoid_summable d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P) a h :
  0 < h -> is_locally_summable_current_field hN0
    (@NormalisedCurrent.measure R h2 n d U hU P hP) (zf (ramp a h)).
Proof.
move=> hh; apply: current_slice_continuous_zero_form_locally_summable.
- exact: distribution_representation_measure (rep d P hP).
- exact: distribution_representation_radon (rep d P hP).
- have hGamma : continuous (fun s : real_line_metric R =>
      (current_slice_trapezoid h a s : real_line_metric R)).
    apply: (@metric_fixed_lipschitz_continuous R _ _ _ h^-1).
      by rewrite invr_ge0; exact: ltW hh.
    move=> t s; rewrite !real_line_metric_distanceE mulrC.
    exact: (@current_slice_radius_trapezoid_lipschitz R a h t s hh).
  exact: (fun x => continuous_comp (@current_slice_composed_continuous R n U u hu x)
    (hGamma (u (set_val x)))).
Qed.

(** Source for [slice_scalar_trapezoid_boundary]: the right-hand side of
    the displayed trapezoid identity of 4.3.4, p. 441, for the current T
    and the positive band width h. *)
Definition slice_scalar_trapezoid_boundary a h (hh : 0 < h) : C m :=
  Q (ramp a h) (@slice_scalar_trapezoid_summable m (bd T) hB a h hh)
    (@slice_scalar_trapezoid_summable m.+1 T hT a h hh).

(** Source for [slice_scalar_open_band_measurable]: the open strip of
    4.3.4, p. 441, is measurable for the variations on the original
    current domain. Supporting lemma. *)
Lemma slice_scalar_open_band_measurable d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P) a b :
  measure_measurable (@NormalisedCurrent.measure R h2 n d U hU P hP)
    (band a b).
Proof.
have hBand : band a b =
    @current_slice_strict_superlevel R n U u a `&`
    @current_slice_strict_sublevel R n U u b.
  apply/seteqP; split=> x.
    by move=> /andP h; exact: h.
  by move=> h; apply/andP.
rewrite hBand.
apply: measure_measurable_intersection.
- exact: distribution_representation_measure (rep d P hP).
- exact: (@current_slice_strict_superlevel_measurable R h2 n U hU u hu d P hP a).
- exact: (@current_slice_strict_sublevel_measurable R h2 n U hU u hu d P hP b).
Qed.

(** Source for [slice_scalar_characteristic_summable]: the characteristic
    coefficients for the one-sided limits of 4.3.4, p. 441, by 4.2.1. *)
Local Lemma slice_scalar_characteristic_summable d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P) A
    (hA : measure_measurable (@NormalisedCurrent.measure R h2 n d U hU P hP) A) :
  is_locally_summable_current_field hN0
    (@NormalisedCurrent.measure R h2 n d U hU P hP) (zf (chi A)).
Proof.
apply: current_slice_zero_form_characteristic_locally_summable hA.
- exact: distribution_representation_measure (rep d P hP).
- exact: distribution_representation_radon (rep d P hP).
Qed.

(** Source for [slice_scalar_q_closed_superlevel]: the closed-superlevel
    form of the left slice in Federer 4.2.1, p. 395, as used in 4.3.4,
    p. 441. Supporting lemma. *)
Local Lemma slice_scalar_q_closed_superlevel r :
  let A := @current_slice_closed_superlevel R n U u r in
  forall hBB hTT, Q (chi A) hBB hTT = Minus r.
Proof.
move=> A hBB hTT.
pose hBt := @current_slice_closed_superlevel_measurable R h2 n U hU u hu m
  (bd T) hB r.
pose hTt := @current_slice_closed_superlevel_measurable R h2 n U hU u hu m.+1
  T hT r.
have hCB := @current_characteristic_contraction_restriction R h2 n m U hU
  (bd T) hB A hBt (zf (chi A)) hBB (fun _ => erefl).
have hCT := @current_characteristic_contraction_restriction R h2 n m.+1 U hU
  T hT A hTt (zf (chi A)) hTT (fun _ => erefl).
rewrite /current_slice_radial_Q hCB hCT.
exact: esym (@current_slice_minus_closed_superlevel_form R h2 n m U hU u hu
  T hT hB r).
Qed.

Variable K : smooth_compact_set hNX U.
Hypothesis hTK : @current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.
Local Notation FK := (@current_flat_norm R h2 n m U hU K).
Local Notation Qh := (@slice_scalar_trapezoid_boundary).

(** Source for [slice_scalar_trapezoid_right_error]: the first one-sided
    flat error of 4.3.4, p. 441, from the strip estimate of 4.2.1. *)
Theorem slice_scalar_trapezoid_right_error r h (hh : 0 < h) :
  (FK (Qh r h hh - Plus r) <= muB (band r (r+h)) + muT (band r (r+h)))%E.
Proof.
pose A := @current_slice_strict_superlevel R n U u r.
pose hBA := @current_slice_strict_superlevel_measurable R h2 n U hU u hu m
  (bd T) hB r.
pose hTA := @current_slice_strict_superlevel_measurable R h2 n U hU u hu m.+1
  T hT r.
pose hBC := @slice_scalar_characteristic_summable m (bd T) hB A hBA.
pose hTC := @slice_scalar_characteristic_summable m.+1 T hT A hTA.
have hPlus := @current_slice_radial_Q_strict_superlevel R h2 n m U hU u hu
  T hT hB r hBC hTC.
rewrite -hPlus /slice_scalar_trapezoid_boundary.
apply: (@current_slice_radial_Q_flat_error R h2 n m U hU T hT hB K hTK
  (band r (r+h))
  (@slice_scalar_open_band_measurable m (bd T) hB r (r+h))
  (@slice_scalar_open_band_measurable m.+1 T hT r (r+h))
  (ramp r h) (chi A) _ hBC _ hTC).
- move=> x /andP [hrx hxh].
  have hOn : A x := hrx.
  rewrite (characteristic_on_set (@CharacteristicFunction.laws R UT A) hOn).
  rewrite current_slice_trapezoid_middle //; last by apply/andP; split; exact: ltW.
  have hLow : 0 <= (u (set_val x)-r)/h by apply: divr_ge0; [lra|exact: ltW hh].
  have hHigh : (u (set_val x)-r)/h <= 1 by rewrite ler_pdivrMr //; lra.
  by rewrite ler0_norm ?subr_le0 //; lra.
- move=> x hx.
  case: (leP (u (set_val x)) r)=> hxr.
    have hOff : ~ A x by rewrite /A /current_slice_strict_superlevel /= ltNge hxr.
    by rewrite (characteristic_off_set (@CharacteristicFunction.laws R UT A) hOff)
      current_slice_trapezoid_below // subrr.
  have hHigh : r+h <= u (set_val x).
    rewrite leNgt; apply/negP=> hxh; apply: hx; by apply/andP.
  have hOn : A x := hxr.
  by rewrite (characteristic_on_set (@CharacteristicFunction.laws R UT A) hOn)
    current_slice_trapezoid_above // subrr.
Qed.

(** Source for [slice_scalar_trapezoid_left_error]: the second one-sided
    flat error of 4.3.4, p. 441, measured on the strict left band. *)
Theorem slice_scalar_trapezoid_left_error r h (hh : 0 < h) :
  (FK (Qh (r-h) h hh - Minus r) <= muB (band (r-h) r) + muT (band (r-h) r))%E.
Proof.
pose A := @current_slice_closed_superlevel R n U u r.
pose hBA := @current_slice_closed_superlevel_measurable R h2 n U hU u hu m
  (bd T) hB r.
pose hTA := @current_slice_closed_superlevel_measurable R h2 n U hU u hu m.+1
  T hT r.
pose hBC := @slice_scalar_characteristic_summable m (bd T) hB A hBA.
pose hTC := @slice_scalar_characteristic_summable m.+1 T hT A hTA.
have hMinus := @slice_scalar_q_closed_superlevel r hBC hTC.
rewrite -hMinus /slice_scalar_trapezoid_boundary.
apply: (@current_slice_radial_Q_flat_error R h2 n m U hU T hT hB K hTK
  (band (r-h) r)
  (@slice_scalar_open_band_measurable m (bd T) hB (r-h) r)
  (@slice_scalar_open_band_measurable m.+1 T hT (r-h) r)
  (ramp (r-h) h) (chi A) _ hBC _ hTC).
- move=> x /andP [hrx hxr].
  have hOff : ~ A x by rewrite /A /current_slice_closed_superlevel /= leNgt hxr.
  rewrite (characteristic_off_set (@CharacteristicFunction.laws R UT A) hOff).
  rewrite current_slice_trapezoid_middle //; last by rewrite subrK; apply/andP; split; exact: ltW.
  rewrite subr0 ger0_norm; last by apply: divr_ge0; [lra|exact: ltW hh].
  by rewrite ler_pdivrMr //; lra.
- move=> x hx.
  case: (leP r (u (set_val x)))=> hrx.
    have hOn : A x := hrx.
    by rewrite (characteristic_on_set (@CharacteristicFunction.laws R UT A) hOn)
      current_slice_trapezoid_above ?subrK // subrr.
  have hLow : u (set_val x) <= r-h.
    rewrite leNgt; apply/negP=> hxr; apply: hx; by apply/andP.
  have hOff : ~ A x by rewrite /A /current_slice_closed_superlevel /= leNgt hrx.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R UT A) hOff)
    current_slice_trapezoid_below // subrr.
Qed.
End SliceScalarTrapezoidLimit.
