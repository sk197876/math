(** Federer (1969), 4.2.1, printed p. 395: the exact mass lower
    semicontinuity estimate for the literal plus slice.  The fixed-radius
    trapezoid bounds and the shrinking-band flat errors give both limits;
    no level-set nullity hypothesis is introduced. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingZero CurrentDomain
  CurrentSpaces CurrentCoefficientNorms CurrentZeroCovectorMaps
  CurrentMeasurableMultiplierUP NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  CurrentMassSealed CurrentMassRepresentation CurrentMassBasic
  CurrentWeakSequenceLimit NormalCurrentsUP NormalCurrentFiniteMass
  CurrentBoundary NormalCurrentBoundary CurrentSlicesUP
  ContinuousRadonFieldLocalIntegral LipschitzUP LipschitzBasic
  LipschitzConstant
  MetricLocalLipschitzContinuity CharacteristicFunctionUP
  CharacteristicFunctionSealed
  ExtendedRealOrderLimit ExtendedRealReciprocalBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds CurrentSliceMass
  CurrentSliceRadiusMass CurrentSliceFlatError CurrentSliceBandLimits
  CurrentSliceMassAssembly CurrentSliceSmoothing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentSliceMassLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Local Notation UT := (current_domain R n U).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation C := (fun k => @current_space R h2 n U hU k).
Variable u : X -> R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u.
Variable T : C m.+1.
Hypothesis hNormal : @is_normal_current R h2 n U hU m.+1 T.
Variable r : R.
Local Notation hT := (hNormal.1.1).
Local Notation bd := (@current_boundary R h2 n m U hU T).
Local Notation hBT := (hNormal.1.2).
Local Notation muT :=
  (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muBT :=
  (@NormalisedCurrent.measure R h2 n m U hU bd hBT).
Local Notation band := (fun h : R => @current_slice_band R n U u r h).
Local Notation coefficient := (fun h (x : UT) =>
  current_slice_trapezoid h r (u (set_val x))).
Local Notation chi := (@CharacteristicFunction.value R UT
  (@current_slice_strict_superlevel R n U u r)).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation L := (metric_lipschitz_constant hLip).
Local Notation f := (fun h : R => (muT (band h) / h%:E)%E).

Let hu : continuous (u : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).

Local Definition current_slice_mass_limit_Q (h : R) (hh : 0 < h) : C m :=
  @current_slice_radial_Q R h2 n m U hU T hT hBT (coefficient h)
    (@current_slice_radius_trapezoid_summable
      R h2 n U hU u hLip r m bd hBT h hh)
    (@current_slice_radius_trapezoid_summable
      R h2 n U hU u hLip r m.+1 T hT h hh).

Theorem current_slice_mass_liminf :
  (M (@current_slice_plus R h2 n m U hU u hu T hT hBT r) <=
    L%:E * positive_radius_lower_limit f)%E.
Proof.
have hLNonnegative : 0 <= L := metric_lipschitz_constant_nonnegative hLip.
have hmT := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hmBT := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU bd hBT)).
have hNormalFinite :=
  @normal_current_finite_normal_mass R h2 n U hU m.+1 T hNormal.
have hTotalT : (@CurrentMass.value R h2 n m.+1 U hU T < +oo)%E.
  exact: le_lt_trans
    (leeDl _ (@current_mass_nonnegative R h2 n m U hU bd)) hNormalFinite.
have hTotalBT : (@CurrentMass.value R h2 n m U hU bd < +oo)%E.
  exact: le_lt_trans
    (leeDr _ (@current_mass_nonnegative R h2 n m.+1 U hU T)) hNormalFinite.
have hFiniteT : (muT setT < +oo)%E.
  by rewrite -(@current_represented_mass_total R h2 n m.+1 U hU T hT).
have hFiniteBT : (muBT setT < +oo)%E.
  by rewrite -(@current_represented_mass_total R h2 n m U hU bd hBT).
have hNonnegative (h : R) : 0 < h -> (0 <= f h)%E.
  move=> hh.
  have hi : (0 <= (h%:E)^-1)%E.
    by rewrite inve_ge0 lee_fin; exact: ltW hh.
  exact: mule_ge0 (measure_nonnegative hmT (band h)) hi.
have hMass h (hh : 0 < h) :
    (M (current_slice_mass_limit_Q hh) <= L%:E * f h)%E.
  have [g [cap [hUniform [hCap [hBound hOff]]]]] :=
    @current_slice_trapezoid_smoothing_exists R h2 n U hU u hLip r h hh.
  have hFixed := @current_slice_fixed_radius_mass_bound
    R h2 n m U hU u hLip T hNormal r h g cap hh hUniform hCap hBound hOff.
  pose hBoundaryNormal :=
    @normal_current_boundary R h2 n U hU m T hNormal.
  have hBoundaryProof : hBoundaryNormal.1.1 = hBT := Prop_irrelevance _ _.
  rewrite hBoundaryProof in hFixed.
  apply: le_trans hFixed _.
  have hScale : ((L/h)%:E * muT (band h) = L%:E * f h)%E.
    by rewrite /f inver (gt_eqF hh)
      (muleC (muT (band h))) muleA -EFinM.
  by rewrite -hScale.
have hWeak rho (hRho : forall i, 0 < rho i < (i.+1%:R:R)^-1) :
    @is_current_weak_sequence_limit R h2 n m U hU
      (fun i => current_slice_mass_limit_Q (andP (hRho i)).1)
      (@current_slice_plus R h2 n m U hU u hu T hT hBT r).
  pose Bs : nat -> set UT := fun i => band (rho i).
  pose fs : nat -> UT -> R := fun i => coefficient (rho i).
  pose hBsBT : forall i, measure_measurable muBT (Bs i) :=
    fun i => @current_slice_radius_band_measurable
      R h2 n U hU u hLip r m bd hBT (rho i).
  pose hBsT : forall i, measure_measurable muT (Bs i) :=
    fun i => @current_slice_radius_band_measurable
      R h2 n U hU u hLip r m.+1 T hT (rho i).
  pose hfsBT : forall i, is_locally_summable_current_field
      (@current_form_comass_real_norm R h2 n 0%N) muBT
      (fun x => @zero_form R X R^o (fs i x)) :=
    fun i => @current_slice_radius_trapezoid_summable
      R h2 n U hU u hLip r m bd hBT (rho i) (andP (hRho i)).1.
  pose hfsT : forall i, is_locally_summable_current_field
      (@current_form_comass_real_norm R h2 n 0%N) muT
      (fun x => @zero_form R X R^o (fs i x)) :=
    fun i => @current_slice_radius_trapezoid_summable
      R h2 n U hU u hLip r m.+1 T hT (rho i) (andP (hRho i)).1.
  pose hChi := @CharacteristicFunction.laws R UT
    (@current_slice_strict_superlevel R n U u r).
  have hErrorBound i x : Bs i x -> `|fs i x - chi x| <= 1.
    move=> hx.
    have hUpperBand : r < u (set_val x) := (andP hx).1.
    pose closedLaw := @CharacteristicFunction.laws R R
      [set t | r + rho i <= t].
    pose strictLaw := @CharacteristicFunction.laws R R [set t | r < t].
    have hSandwich := @current_slice_trapezoid_between_characteristics
      R (rho i) r (u (set_val x)) (andP (hRho i)).1.
    have hClosedNonnegative : 0 <= @CharacteristicFunction.value R R
        [set t | r + rho i <= t] (u (set_val x)).
      case: (pselect (r + rho i <= u (set_val x))) => hCase.
      - by rewrite (characteristic_on_set closedLaw hCase).
      - by rewrite (characteristic_off_set closedLaw hCase).
    have hStrictBounded : @CharacteristicFunction.value R R
        [set t | r < t] (u (set_val x)) <= 1.
      case: (pselect (r < u (set_val x))) => hCase.
      - by rewrite (characteristic_on_set strictLaw hCase).
      - by rewrite (characteristic_off_set strictLaw hCase).
    have hGammaLow : 0 <= fs i x.
      exact: le_trans hClosedNonnegative (andP hSandwich).1.
    have hGammaHigh : fs i x <= 1.
      exact: le_trans (andP hSandwich).2 hStrictBounded.
    have hChiOne : chi x = 1 := characteristic_on_set hChi hUpperBand.
    have hDifferenceNonpositive : fs i x - chi x <= 0.
      by rewrite hChiOne; lra.
    rewrite (ler0_norm hDifferenceNonpositive) hChiOne; lra.
  have hErrorOff i x : ~ Bs i x -> fs i x - chi x = 0.
    move=> hx.
    case: (leP (u (set_val x)) r) => hBelow.
    - have hNotAbove : ~ r < u (set_val x) by lra.
      rewrite /fs /coefficient
        (current_slice_trapezoid_below (andP (hRho i)).1 hBelow)
        (characteristic_off_set hChi hNotAbove) subrr //.
    - case: (ltP (u (set_val x)) (r + rho i)) => hUpper.
      + exfalso; apply: hx.
        have hInBand : r < u (set_val x) < r + rho i :=
          introT andP (conj hBelow hUpper).
        exact: hInBand.
      + have hStrictAbove : r < u (set_val x) := hBelow.
        rewrite /fs /coefficient
          (current_slice_trapezoid_above (andP (hRho i)).1 hUpper)
          (characteristic_on_set hChi hStrictAbove) subrr //.
  have hRightT := @current_slice_band_measure_right_zero
    R UT (fun x => u (set_val x)) r muT hmT hFiniteT
    (fun h => @current_slice_radius_band_measurable
      R h2 n U hU u hLip r m.+1 T hT h).
  have hRightBT := @current_slice_band_measure_right_zero
    R UT (fun x => u (set_val x)) r muBT hmBT hFiniteBT
    (fun h => @current_slice_radius_band_measurable
      R h2 n U hU u hLip r m bd hBT h).
  have hLimitT : extended_order_limit (fun i => muT (Bs i)) 0.
    apply: (@current_slice_positive_right_zero_sequence
      R (fun h => muT (band h)) rho _ hRho hRightT.2).
    move=> h _; exact: measure_nonnegative hmT (band h).
  have hLimitBT : extended_order_limit (fun i => muBT (Bs i)) 0.
    apply: (@current_slice_positive_right_zero_sequence
      R (fun h => muBT (band h)) rho _ hRho hRightBT.2).
    move=> h _; exact: measure_nonnegative hmBT (band h).
  exact: (@current_slice_normal_flat_radius_error_limit_weak
    R h2 n m U hU u hu T hNormal r Bs fs hBsBT hBsT hfsBT hfsT
    hErrorBound hErrorOff hLimitBT hLimitT).
exact: (@current_slice_radial_weak_lower_bound
  R h2 n m U hU (@current_slice_plus R h2 n m U hU u hu T hT hBT r)
  (fun h hh => current_slice_mass_limit_Q hh) f L hLNonnegative
  hNonnegative hMass hWeak).
Qed.

End CurrentSliceMassLimit.
