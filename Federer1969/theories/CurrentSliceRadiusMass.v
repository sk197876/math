(** Federer (1969), 4.2.1, printed p. 395: the fixed-radius mass
    estimate for the literal trapezoid coefficient.  Weak lower
    semicontinuity passes the sharp differential bounds to the
    coefficient limit.  Normality supplies finite total variation;
    no endpoint-null, positive-Lipschitz, or artificial compactness
    hypothesis is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom RealNormUP RealMetricBackground
  ScalarApproximateTargetTopology NormMetric NormMetricContinuity
  NormMetricScaleContinuity
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingZero CurrentDomain
  CurrentSpaces CurrentBoundary CurrentCoefficientNorms CurrentZeroCovectorMaps
  NormBoundedLinearTopology CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableMultiplierUP CurrentMeasurableProducts
  CurrentMeasurableSmoothAgreement CurrentContraction CurrentDegreeTransportIdentity
  CurrentScalarBoundaryContraction SmoothCurrentExteriorDerivative
  CurrentWeakSequenceLimit CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentWeightedApproximationMassLimit NormalCurrentsUP NormalCurrentBoundary
  CompactRepresentedCurrentMass DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic MeasureFiniteClosure
  ContinuousRadonFieldLocalIntegral LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity ExtendedRealOrderLimit RealErrorOrderLimit
  RealFiniteSequenceScaleLimit CurrentSliceMass CurrentSlicesUP
  CurrentSliceDifferentialMass CurrentSliceCoefficientConvergence
  IsotropyGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalZeroFormSequenceMass.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n).
Local Notation Y := (A_m X R^o 0%N).
Local Notation NY := (fun d => @current_form_comass R h2 n d).
Local Notation E := (@current_smooth_space R h2 n U hU 0%N).
Local Notation ev := (fun d => @current_smooth_value R h2 n U hU d).
Local Notation d := (@smooth_current_exterior_derivative R h2 n 0 U hU).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable T : @current_space R h2 n U hU m.+1.
Hypothesis hNormal : @is_normal_current R h2 n U hU m.+1 T.
Local Notation hT := hNormal.1.1.
Local Notation bd := (@current_boundary R h2 n m U hU T).
Local Notation hBoundaryNormal := (@normal_current_boundary R h2 n U hU m T hNormal).
Local Notation hBT := hBoundaryNormal.1.1.
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muB := (@NormalisedCurrent.measure R h2 n m U hU bd hBT).
Variable f : UT U -> Y.
Hypothesis hfT : is_locally_summable_current_field
  (@current_form_comass_real_norm R h2 n 0%N) muT f.
Hypothesis hfB : is_locally_summable_current_field
  (@current_form_comass_real_norm R h2 n 0%N) muB f.
Variable g : nat -> E.
Variable B : set (UT U).
Hypothesis hB : measure_measurable muT B.
Variables (cap : nat -> R) (c v : R).

(** A natural-sequence form of the fixed-radius argument.  The weak limit
    is the actual measurable zero-form contraction.  The real number v is
    the finite band variation, so multiplication of the cap limit needs no
    infinite extended-real convention. *)
Theorem current_normal_zero_form_sequence_mass_bound :
  muT B = v%:E ->
  (forall delta, 0 < delta -> exists N, forall i, (N <= i)%N ->
    forall x : UT U, NY 0%N
      (f x - ev 0%N (g i) (set_val x)) < delta) ->
  (forall epsilon, 0 < epsilon -> exists N, forall i, (N <= i)%N ->
    `|cap i-c| < epsilon) ->
  (forall i x, B x -> NY 1%N (ev 1%N (d (g i)) (set_val x)) <= cap i) ->
  (forall i x, ~ B x -> ev 1%N (d (g i)) (set_val x) = 0) ->
  (M (@current_measurable_contraction R h2 n 0%N m U hU bd hBT f hfB -
      @current_boundary R h2 n m U hU
        (@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT f hfT))
    <= c%:E * muT B)%E.
Proof.
move=> hV hUniform hCap hBound hOff.
pose P := fun i => @current_contraction R h2 n 0%N m U hU (g i) bd -
  @current_boundary R h2 n m U hU
    (@current_contraction R h2 n 0%N m.+1 U hU (g i) T).
pose Q := @current_measurable_contraction R h2 n 0%N m U hU bd hBT f hfB -
  @current_boundary R h2 n m U hU
    (@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT f hfT).
have hWeak : @is_current_weak_sequence_limit R h2 n m U hU P Q.
  exact: (@current_normal_zero_form_boundary_difference_weak_limit
    R h2 n m U hU T hNormal f hfT hfB g hUniform).
have hCapOrder : extended_order_limit (fun i => (cap i)%:E) c%:E.
  exact: real_error_extended_order_limit hCap.
have hProductOrder := @real_finite_sequence_limit_right_scale R cap c v hCapOrder.
have hProductError epsilon : 0 < epsilon -> exists N, forall i, (N <= i)%N ->
    `|cap i*v-c*v| < epsilon.
  exact: @extended_finite_order_limit_error R (fun i => cap i*v) (c*v) epsilon
    hProductOrder.
rewrite hV -EFinM.
apply: (@current_mass_weak_convergent_bounds R h2 n m U hU P Q hWeak
  (fun i => cap i*v) (c*v)); last exact: hProductError.
move=> i.
have hScalar := @current_scalar_boundary_contraction R h2 n m U hU T (g i).
rewrite current_degree_transport_identity in hScalar.
have hEquation : P i = @current_contraction R h2 n 1%N m U hU (d (g i)) T.
  by rewrite /P hScalar opprB addrC subrK.
rewrite hEquation.
have hMass := @current_smooth_differential_contraction_mass_bound
  R h2 n m U hU T hT B hB (g i) (cap i) (hBound i) (hOff i).
by rewrite hV -EFinM in hMass.
Qed.
End NormalZeroFormSequenceMass.

Section FixedRadiusMass.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU : clear implicits.
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation UT := (current_domain R n).
Local Notation Y := (A_m X R^o 0%N).
Local Notation NY := (fun d => @current_form_comass R h2 n d).
Local Notation hNY := (fun d => @current_form_comass_real_norm R h2 n d).
Local Notation C := (fun d => @current_space R h2 n U hU d).
Local Notation E := (@current_smooth_space R h2 n U hU 0%N).
Local Notation ev := (fun d => @current_smooth_value R h2 n U hU d).
Local Notation d := (@smooth_current_exterior_derivative R h2 n 0 U hU).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable u : X -> R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u.
Variable T : C m.+1.
Hypothesis hNormal : @is_normal_current R h2 n U hU m.+1 T.
Variable r : R.
Local Notation hT := hNormal.1.1.
Local Notation bd := (@current_boundary R h2 n m U hU T).
Local Notation hBoundaryNormal := (@normal_current_boundary R h2 n U hU m T hNormal).
Local Notation hBT := hBoundaryNormal.1.1.
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muB := (@NormalisedCurrent.measure R h2 n m U hU bd hBT).
Local Notation coefficient := (fun h (x : UT U) =>
  @current_scalar_zero_form R n (current_slice_trapezoid h r (u (set_val x)))).
Local Notation band := (fun h : R => @current_slice_band R n U u r h).

(** The scalar-to-zero-form identification is continuous in the exact
    current comass norm. *)
Lemma current_slice_radius_scalar_zero_form_continuous (f : UT U -> R) :
  continuous (f : UT U -> real_line_metric R) ->
  continuous (fun x : UT U =>
    (@current_scalar_zero_form R n (f x) : real_norm_metric_space (hNY 0%N))).
Proof.
move=> hf.
have hMap := @norm_bounded_linear_continuous R R^o Y
  (fun c : R^o => `|c|) (NY 0%N) (@scalar_absolute_value_norm R) (hNY 0%N)
  (@current_scalar_zero_form R n) (@current_scalar_zero_form_bounded R h2 n).
have hZero : continuous (fun c : real_line_metric R =>
    (@current_scalar_zero_form R n c : real_norm_metric_space (hNY 0%N))).
  move=> c.
  exact: (continuous_comp (@real_scalar_norm_identity_continuous R c) (hMap c)).
by move=> x; exact: (continuous_comp (hf x) (hZero (f x))).
Qed.

(** The literal trapezoid has reciprocal-width Lipschitz bound for every
    positive width. *)
Lemma current_slice_radius_trapezoid_lipschitz (h t s : R) : 0 < h ->
  `|current_slice_trapezoid h r t-current_slice_trapezoid h r s| <=
    `|t-s|/h.
Proof.
move=> hh.
pose A : R := (`|t-r| - `|s-r|) - (`|t-r-h| - `|s-r-h|).
have hDiff : current_slice_trapezoid h r t-current_slice_trapezoid h r s =
    A/(2*h).
  by rewrite /current_slice_trapezoid /A; ring.
have hDen : 0 < 2*h by lra.
have hFirst := ler_dist_dist (t-r) (s-r).
have hSecond := ler_dist_dist (t-r-h) (s-r-h).
have hFirstDiff : (t-r)-(s-r) = t-s by ring.
have hSecondDiff : (t-r-h)-(s-r-h) = t-s by ring.
rewrite hFirstDiff in hFirst; rewrite hSecondDiff in hSecond.
have hNum : `|A| <= 2*`|t-s|.
  have hTriangle := ler_normB (`|t-r| - `|s-r|) (`|t-r-h| - `|s-r-h|).
  have hSum := lerD hFirst hSecond.
  have hEq : `|t-s|+`|t-s| = 2*`|t-s| by ring.
  rewrite hEq in hSum.
  exact: le_trans hTriangle hSum.
have hInv : 0 <= (2*h)^-1 by rewrite invr_ge0; exact: ltW hDen.
have hProduct := ler_wpM2r hInv hNum.
have hScale : 2*`|t-s|/(2*h) = `|t-s|/h by field; lra.
rewrite hScale in hProduct.
rewrite hDiff normf_div (ger0_norm (ltW hDen)); exact: hProduct.
Qed.

(** The literal trapezoid composed with a globally metric-Lipschitz u is
    continuous on the original current domain for every positive width. *)
Lemma current_slice_radius_trapezoid_continuous (h : R) : 0 < h ->
  continuous ((fun x : UT U => current_slice_trapezoid h r (u (set_val x))) :
    UT U -> real_line_metric R).
Proof.
move=> hh.
have hu : continuous (u : XT -> real_line_metric R).
  exact: metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
have hUContinuous : continuous
    ((fun x : UT U => u (set_val x)) : UT U -> real_line_metric R).
  move=> x; apply: (@continuous_comp (UT U) XT (real_line_metric R) set_val u x).
  - exact: (@set_type_val_continuous XT U x).
  - exact: hu (set_val x).
have hLipGamma (t s : real_line_metric R) :
    mdist ((current_slice_trapezoid h r t : real_line_metric R))
      (current_slice_trapezoid h r s) <= h^-1*mdist t s.
  have hBound := current_slice_radius_trapezoid_lipschitz (h:=h) t s hh.
  change (is_true (`|current_slice_trapezoid h r t-
    current_slice_trapezoid h r s| <= h^-1*`|t-s|)).
  have hScale : h^-1*`|t-s| = `|t-s|/h by ring.
  by rewrite hScale.
have hGamma : continuous (fun t : real_line_metric R =>
    (current_slice_trapezoid h r t : real_line_metric R)).
  move=> t W hW.
  have [e he hball] := proj1 (metricType_numDomainType.nbhs_mdistP
    ((current_slice_trapezoid h r t : real_line_metric R)) W) hW.
  have hHNN : 0 <= h^-1 by rewrite invr_ge0; exact: ltW hh.
  have hpos : 0 < 1+h^-1 by rewrite ltr_pwDl.
  have hd : 0 < e/(1+h^-1) by rewrite divr_gt0.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP
    (t : real_line_metric R) _)).
  exists (e/(1+h^-1))=>// y hy; apply: hball.
  apply: le_lt_trans (hLipGamma t y) _.
  have hle : h^-1*mdist t y <= (1+h^-1)*mdist t y.
    apply: ler_wpM2r; first exact: mdist_ge0.
    by rewrite lerDr.
  apply: le_lt_trans hle _.
  rewrite mulrC -ltr_pdivlMr //; exact: hy.
by move=> x; exact: (continuous_comp (hUContinuous x) (hGamma (u (set_val x)))).
Qed.

(** The open strict band is measurable for every represented-current
    variation, without any assumption on either endpoint level. *)
Lemma current_slice_radius_band_measurable k (S : C k)
    (hS : @is_integration_representable_current R h2 n k U hU S) (h : R) :
  measure_measurable (@NormalisedCurrent.measure R h2 n k U hU S hS)
    (band h).
Proof.
pose mu := @NormalisedCurrent.measure R h2 n k U hU S hS.
pose hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n k U hU S hS)).
pose hu : continuous (u : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
have hSuper := @current_slice_strict_superlevel_measurable R h2 n U hU u hu k S hS r.
have hSub := @current_slice_strict_sublevel_measurable R h2 n U hU u hu k S hS (r+h).
have hSet : band h =
    @current_slice_strict_superlevel R n U u r `&`
      @current_slice_strict_sublevel R n U u (r+h).
  apply/seteqP; split=> x.
  - by move=> /andP [hxLow hxHigh]; split.
  - by move=> [hxLow hxHigh]; apply/andP; split.
rewrite hSet.
exact: (@measure_measurable_intersection R (UT U) mu hm _ _ hSuper hSub).
Qed.

(** Continuous Radon summability supplies the actual witness for the
    trapezoid zero-form on either original variation measure. *)
Lemma current_slice_radius_trapezoid_summable k (S : C k)
    (hS : @is_integration_representable_current R h2 n k U hU S) (h : R) :
  0 < h ->
  is_locally_summable_current_field (hNY 0%N)
    (@NormalisedCurrent.measure R h2 n k U hU S hS) (coefficient h).
Proof.
move=> hh.
pose mu := @NormalisedCurrent.measure R h2 n k U hU S hS.
pose hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n k U hU S hS).
pose hm := distribution_representation_measure hBase.
pose hr := distribution_representation_radon hBase.
apply: (@continuous_radon_field_locally_summable R (UT U) Y (NY 0%N)
  (hNY 0%N) mu hm hr (coefficient h)).
exact: current_slice_radius_scalar_zero_form_continuous
  (current_slice_radius_trapezoid_continuous (h:=h) hh).
Qed.

(** Fixed-radius estimate of Federer 4.2.1, p. 395.  The approximants are
    actual smooth zero-forms, their differentials vanish off the strict
    band, and their real comass caps converge to Lip(u)/h. *)
Theorem current_slice_fixed_radius_mass_bound
    (h : R) (g : nat -> E) (cap : nat -> R) :
  forall hh : 0 < h,
  (forall delta, 0 < delta -> exists N, forall i, (N <= i)%N ->
    forall x : UT U, NY 0%N
      (coefficient h x - ev 0%N (g i) (set_val x)) < delta) ->
  (forall epsilon, 0 < epsilon -> exists N, forall i, (N <= i)%N ->
    `|cap i-(metric_lipschitz_constant hLip)/h| < epsilon) ->
  (forall i x, band h x ->
    NY 1%N (ev 1%N (d (g i)) (set_val x)) <= cap i) ->
  (forall i x, ~ band h x ->
    ev 1%N (d (g i)) (set_val x) = 0) ->
  (M (@current_measurable_contraction R h2 n 0%N m U hU bd hBT
        (coefficient h) (current_slice_radius_trapezoid_summable (h:=h) hBT hh) -
      @current_boundary R h2 n m U hU
        (@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT
          (coefficient h) (current_slice_radius_trapezoid_summable (h:=h) hT hh)))
    <= ((metric_lipschitz_constant hLip)/h)%:E * muT (band h))%E.
Proof.
move=> hh hUniform hCap hBound hOff.
have hBand := current_slice_radius_band_measurable (S:=T) hT h.
have hFinite := @compact_represented_current_finite_mass
  R h2 n m.+1 U hU T hT hNormal.2.
have [mass [hMassNonnegative hMass]] := @current_finite_mass_value
  R h2 n m.+1 U hU T hFinite.
have hTotal : muT setT = mass%:E.
  by rewrite -(@current_represented_mass_total R h2 n m.+1 U hU T hT) hMass.
pose hmT := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hAbove : (muT (band h) < +oo)%E.
  have hLe : (muT (band h) <= muT setT)%E.
    apply: (@measure_mono R (UT U) muT hmT) => x hx; exact: Logic.I.
  rewrite hTotal in hLe.
  exact: le_lt_trans hLe (ltry mass).
have hNumber : muT (band h) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hmT (band h))).
  exact: hAbove.
pose v := fine (muT (band h)).
have hV : muT (band h) = v%:E by rewrite /v fineK.
exact: (@current_normal_zero_form_sequence_mass_bound
  R h2 n m U hU T hNormal (coefficient h)
  (current_slice_radius_trapezoid_summable (h:=h) hT hh)
  (current_slice_radius_trapezoid_summable (h:=h) hBT hh) g
  (band h) hBand cap ((metric_lipschitz_constant hLip)/h) v
  hV hUniform hCap hBound hOff).
Qed.
End FixedRadiusMass.
