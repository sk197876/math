(** Federer (1969), 4.2.1, pp. 395--396: the radial lower limit is
    finite almost everywhere, the plus slices are normal almost everywhere,
    and their masses satisfy the strict interval upper-integral estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentFiniteMassNegation CurrentFiniteMassRepresentation CurrentSlicesUP
  CurrentSliceMass CurrentSliceMassLimit CurrentSliceRelations
  CurrentSliceFlatError CurrentSliceMonotoneIntegral LipschitzUP LipschitzBasic
  LipschitzConstant MetricLocalLipschitzContinuity
  NormalCurrentsUP NormalCurrentBoundary
  NormalCurrentFiniteMass CurrentNormalMass CompactRepresentedCurrentMass
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureUpperAlmostEquality PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages PartialZeroExtension MeasureIntegralBounds
  MeasureSubsetIntegral
  PositiveRadiusLimits PositiveRadiusLimitBounds ExtendedRealBounds
  ExtendedRealOrderTopology LebesgueScalarMeasure
  MeasurableFunctionUP BorelFunctionBasic BorelRegularMeasureUP
  RadonBorelRegularity TopologicalBorel SmoothCompactSet
  SummableRealFunctionUP Hom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section CurrentSliceRadialFiniteness.
Variable R : realType.
Variable X : choiceType.
Variables (mu : set X -> \bar R) (u : X -> R).
Hypothesis hm : is_measure mu.
Hypothesis hfin : mu setT < +oo.
Hypothesis hu : is_measure_measurable_function mu
  (partial_function_total (u : X -> real_line_metric R)).

Local Notation radial := (fun r h =>
  mu (current_slice_monotone_open_band u r h) / h%:E).

(** Source for [current_slice_monotone_radial_finite_ae]: the genuine
    almost-everywhere derivative of the distribution function bounds the
    nonnegative radial lower limit by a finite real number. *)
Theorem current_slice_monotone_radial_finite_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    positive_radius_lower_limit (radial r) \is a fin_num].
Proof.
have hL := lebesgue_scalar_is_measure R.
have [_ [_ hD]] := @current_slice_monotone_distribution_derivative_properties
  R X mu u hm hfin.
apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL _ _ _ hD).
move=> r [v [hv hder]].
have hLe := @current_slice_monotone_radial_liminf_le_derivative
  R X mu u hm hfin hu r v hder.
have hNonnegative : 0 <= positive_radius_lower_limit (radial r).
  apply: positive_radius_lower_nonnegative=> h hh.
  have hi : (0 <= (h%:E)^-1)%E.
    by rewrite inver ?gt_eqF // lee_fin invr_ge0 ltW.
  exact: mule_ge0 (measure_nonnegative hm _) hi.
change (positive_radius_lower_limit (fun h:R =>
  mu (current_slice_monotone_open_band u r h) / h%:E) \is a fin_num).
rewrite (ge0_fin_numE hNonnegative).
exact: le_lt_trans hLe (ltry v).
Qed.

End CurrentSliceRadialFiniteness.

Section CurrentSliceUpperIntegralCongruence.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.

(** Source for [current_slice_zero_extension_almost_equal]: null changes
    commute with restriction by zero extension, without measurability of the
    integrands or of the spatial domain. *)
Lemma current_slice_zero_extension_almost_equal (A : set X)
    (F G : partial_function X (extended_real_line R)) :
  measure_almost_equal mu F G ->
  measure_almost_equal mu
    (partial_function_zero_extension (0 : extended_real_line R) A F)
    (partial_function_zero_extension (0 : extended_real_line R) A G).
Proof.
move=> hFG; apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hFG).
move=> x [z [hF hG]]; case: (pselect (A x))=> hx.
- exists z; split; apply/partial_function_zero_extension_graph;
    left; by split.
- exists 0; split; apply/partial_function_zero_extension_graph;
    right; by split.
Qed.

(** Source for [current_slice_subset_upper_integral_almost_equal]: subset
    upper integrals are invariant under almost-everywhere equality. *)
Theorem current_slice_subset_upper_integral_almost_equal (A : set X)
    (F G : partial_function X (extended_real_line R)) :
  measure_almost_equal mu F G ->
  measure_subset_upper_integral mu A F = measure_subset_upper_integral mu A G.
Proof.
move=> hFG.
rewrite /measure_subset_upper_integral.
apply:(@measure_upper_integral_almost_equal R X mu hm).
exact:(current_slice_zero_extension_almost_equal A hFG).
Qed.

End CurrentSliceUpperIntegralCongruence.

Section CurrentSliceComposedMeasurable.
Variable R : realType.
Hypothesis h2 : ((1 + 1 : R) != 0)%R.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Variable T : @current_space R h2 n U hU k.
Hypothesis hT : @is_integration_representable_current R h2 n k U hU T.

(** Source for [current_slice_composed_measurable]: continuity of the
    slicing parameter on the current domain and Radon Borel regularity give
    the distribution-function measurability hypothesis. *)
Theorem current_slice_composed_measurable :
  is_measure_measurable_function
    (@NormalisedCurrent.measure R h2 n k U hU T hT)
    (partial_function_total
      (fun x : UT => (u (set_val x) : real_line_metric R))).
Proof.
pose hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n k U hU T hT)).
constructor.
- rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hm.
- move=> V hV; rewrite partial_function_total_preimage.
  exact: (current_slice_borel_preimage_measurable hu hT (open_borel_set hV)).
Qed.

End CurrentSliceComposedMeasurable.

Section CurrentSliceNormalAlmostEverywhere.
Variable R : realType.
Hypothesis h2 : ((1 + 1 : R) != 0)%R.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C := (fun k => @current_space R h2 n U hU k).
Variable u : X -> R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u.
Variable T : C m.+1.
Hypothesis hNormal : @is_normal_current R h2 n U hU m.+1 T.

Let hu : continuous (u : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
Local Notation hT := (hNormal.1.1).
Local Notation hBT := (hNormal.1.2).
Local Notation bd := (@current_boundary R h2 n m U hU T).
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation L := (metric_lipschitz_constant hLip).
Local Notation slice := (fun r =>
  @current_slice_plus R h2 n m U hU u hu T hT hBT r).
Local Notation radial := (fun r h =>
  muT (current_slice_monotone_open_band
    (fun x : UT => u (set_val x)) r h) / h%:E).

Local Lemma current_slice_normal_measure_finite : muT setT < +oo.
Proof.
have hMassT := @compact_represented_current_finite_mass
  R h2 n m.+1 U hU T hT hNormal.2.
by rewrite -(@current_represented_mass_total R h2 n m.+1 U hU T hT).
Qed.

Local Lemma current_slice_normal_radial_finite_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    positive_radius_lower_limit (radial r) \is a fin_num].
Proof.
pose hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
exact: (@current_slice_monotone_radial_finite_ae R UT muT
  (fun x : UT => u (set_val x)) hm current_slice_normal_measure_finite
  (@current_slice_composed_measurable R h2 n m.+1 U hU u hu T hT)).
Qed.

(** Source for [current_slice_plus_mass_finite_ae]: the mass bound and the
    genuine distribution-function derivative make every plus-slice mass
    finite almost everywhere. *)
Theorem current_slice_plus_mass_finite_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    M (slice r) < +oo].
Proof.
have hL := lebesgue_scalar_is_measure R.
apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL _ _ _
  current_slice_normal_radial_finite_ae).
move=> r hr.
have hBound : M (slice r) <= L%:E * positive_radius_lower_limit (radial r).
  exact: (@current_slice_mass_liminf R h2 n m U hU u hLip T hNormal r).
apply: le_lt_trans hBound _.
by rewrite -(fineK hr) -EFinM; exact: ltry.
Qed.

(** Source for [current_slice_plus_fine_mass_ae]: finite almost-everywhere
    mass makes the real truncation by [fine] agree with the original extended
    mass almost everywhere. *)
Theorem current_slice_plus_fine_mass_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    (fine (M (slice r)))%:E = M (slice r)].
Proof.
have hL := lebesgue_scalar_is_measure R.
apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL _ _ _
  current_slice_plus_mass_finite_ae).
move=> r hr.
have hNumber : M (slice r) \is a fin_num.
  by rewrite ge0_fin_numE ?current_mass_nonnegative.
exact: (fineK hNumber).
Qed.

(** Source for [current_slice_plus_fine_radial_bound_ae]: the real-valued
    truncated slice mass satisfies the radial hypothesis of the monotone
    interval-integral theorem, again without measurability of slice mass. *)
Theorem current_slice_plus_fine_radial_bound_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    (fine (M (slice r)))%:E <=
      L%:E * positive_radius_lower_limit (radial r)].
Proof.
have hL1 := lebesgue_scalar_is_measure R.
apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL1 _ _ _
  current_slice_plus_fine_mass_ae).
move=> r hr; rewrite /= hr.
exact: (@current_slice_mass_liminf R h2 n m U hU u hLip T hNormal r).
Qed.

(** Source for [current_slice_plus_open_interval_upper_integral]: strict
    finite-endpoint interval upper-integral form of the slice-mass estimate.
    The zero Lipschitz constant is included through the general monotone
    theorem; no measurability premise is imposed on slice mass. *)
Theorem current_slice_plus_open_interval_upper_integral (a b : R) :
  measure_subset_upper_integral (@lebesgue_scalar_measure R) `]a,b[
    (partial_function_total (fun r => M (slice r))) <=
  L%:E * muT (current_slice_monotone_between
    (fun x : UT => u (set_val x)) a b).
Proof.
have hL1 := lebesgue_scalar_is_measure R.
pose f := fun r => fine (M (slice r)).
pose hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hBound := current_slice_plus_fine_radial_bound_ae.
have hEstimate := @current_slice_monotone_open_interval_upper_integral
  R UT muT (fun x => u (set_val x)) f L a b hm
  current_slice_normal_measure_finite
  (@current_slice_composed_measurable R h2 n m.+1 U hU u hu T hT)
  (metric_lipschitz_constant_nonnegative hLip) hBound.
have hAlmost : measure_almost_equal (@lebesgue_scalar_measure R)
    (partial_function_total (fun r => M (slice r))) (real_total_integrand f).
  apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL1 _ _ _
    current_slice_plus_fine_mass_ae)=> r hr.
  exists (M (slice r)); split; first by [].
  by apply/real_total_integrand_graph.
rewrite (current_slice_subset_upper_integral_almost_equal hL1 `]a,b[ hAlmost).
exact: hEstimate.
Qed.

(** Source for [current_slice_plus_extended_interval_upper_integral]: the
    same strict estimate with arbitrary extended endpoints.  Both the real
    integration domain and the spatial band use their strict inequalities. *)
Theorem current_slice_plus_extended_interval_upper_integral
    (a b : \bar R) :
  measure_subset_upper_integral (@lebesgue_scalar_measure R)
    (current_slice_monotone_extended_interval a b)
    (partial_function_total (fun r => M (slice r))) <=
  L%:E * muT (current_slice_monotone_extended_band
    (fun x : UT => u (set_val x)) a b).
Proof.
have hL1 := lebesgue_scalar_is_measure R.
pose f := fun r => fine (M (slice r)).
pose hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hBound := current_slice_plus_fine_radial_bound_ae.
have hEstimate := @current_slice_monotone_extended_interval_upper_integral
  R UT muT (fun x => u (set_val x)) f L a b hm
  current_slice_normal_measure_finite
  (@current_slice_composed_measurable R h2 n m.+1 U hU u hu T hT)
  (metric_lipschitz_constant_nonnegative hLip) hBound.
have hAlmost : measure_almost_equal (@lebesgue_scalar_measure R)
    (partial_function_total (fun r => M (slice r))) (real_total_integrand f).
  apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL1 _ _ _
    current_slice_plus_fine_mass_ae)=> r hr.
  exists (M (slice r)); split; first by [].
  by apply/real_total_integrand_graph.
rewrite (current_slice_subset_upper_integral_almost_equal hL1
  (current_slice_monotone_extended_interval a b) hAlmost).
exact: hEstimate.
Qed.

End CurrentSliceNormalAlmostEverywhere.

Section CurrentSliceNormalBoundary.
Variable R : realType.
Hypothesis h2 : ((1 + 1 : R) != 0)%R.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation C := (fun k => @current_space R h2 n U hU k).
Variable u : X -> R.
Hypothesis hLip : @is_metric_lipschitz R XT (real_line_metric R) setT u.
Variable T : C m.+1.
Hypothesis hNormal : @is_normal_current R h2 n U hU m.+1 T.

Let hu : continuous (u : XT -> real_line_metric R) :=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
Local Notation slice := (fun r =>
  @current_slice_plus R h2 n m U hU u hu T hNormal.1.1 hNormal.1.2 r).

(** Source for [current_slice_plus_normal_ae]: plus slices are normal almost
    everywhere.  Degree zero uses finite mass alone.  In positive degree the
    same estimate applied to the normal boundary and the boundary-slice sign
    relation bound both summands of the normal mass. *)
Theorem current_slice_plus_normal_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    @is_normal_current R h2 n U hU m (slice r)].
Proof.
have hL1 := lebesgue_scalar_is_measure R.
case: m T hNormal => [|j] T0 hN0.
- have hFinite := @current_slice_plus_mass_finite_ae
    R h2 n 0 U hU u hLip T0 hN0.
  pose K := @Build_smooth_compact_set R X NX hNX U
    (@current_support R h2 n U hU 1 T0) (fun x hx => hx.1) hN0.2.
  apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL1 _ _ _
    hFinite)=> r hr; split.
  + exact: (@finite_normal_mass_locally_normal R h2 n U hU 0
      (@current_slice_plus R h2 n 0 U hU u hu T0 hN0.1.1 hN0.1.2 r) hr).
  + exact: (@current_support_compact_bound R h2 n 0 U hU K _
      (@current_slice_plus_support_current R h2 n 0 U hU u hu T0
        hN0.1.1 hN0.1.2 r)).
- pose B : C j.+1 := (@current_boundary R h2 n j.+1 U hU) T0.
  pose K := @Build_smooth_compact_set R X NX hNX U
    (@current_support R h2 n U hU j.+2 T0) (fun x hx => hx.1) hN0.2.
  have hBCompact : compact [set x : XT | @current_support R h2 n U hU j.+1 B x].
    exact: (@current_support_compact_bound R h2 n j.+1 U hU K B
      (@current_boundary_support_subset R h2 n j.+1 U hU T0)).
  pose hNormalB : @is_normal_current R h2 n U hU j.+1 B :=
    conj (conj hN0.1.2 (@current_slice_double_boundary_represented
      R h2 n j U hU T0)) hBCompact.
  have hFiniteB := @current_slice_plus_mass_finite_ae
    R h2 n j U hU u hLip B hNormalB.
  have hFinite := @current_slice_plus_mass_finite_ae
    R h2 n j.+1 U hU u hLip T0 hN0.
  have hBoth := measure_almost_everywhere_and hL1 hFinite hFiniteB.
  apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL1 _ _ _
    hBoth)=> r [hr hrB]; split.
  + apply: finite_normal_mass_locally_normal.
    have hBoundaryRelation := @current_boundary_slice_plus
      R h2 n j U hU u hu T0 hN0.1.1 hN0.1.2 r.
    pose hBB := @current_slice_double_boundary_represented R h2 n j U hU T0.
    have hrB' : @CurrentMass.value R h2 n j U hU
        (@current_slice_plus R h2 n j U hU u hu
          ((@current_boundary R h2 n j.+1 U hU) T0) hN0.1.2 hBB r) < +oo.
      have hP1 : hNormalB.1.1 = hN0.1.2 := Prop_irrelevance _ _.
      have hP2 : hNormalB.1.2 = hBB := Prop_irrelevance _ _.
      by move: hrB; rewrite hP1 hP2.
    have hNegation := current_finite_mass_negation hrB'.
    change (@CurrentMass.value R h2 n j.+1 U hU
        (@current_slice_plus R h2 n j.+1 U hU u hu T0 hN0.1.1 hN0.1.2 r) +
      @CurrentMass.value R h2 n j U hU
        (@current_boundary R h2 n j U hU
          (@current_slice_plus R h2 n j.+1 U hU u hu T0 hN0.1.1 hN0.1.2 r))
      < +oo).
    rewrite hBoundaryRelation hNegation.
    exact: (lte_add_pinfty hr hrB').
  + exact: (@current_support_compact_bound R h2 n j.+1 U hU K _
      (@current_slice_plus_support_current R h2 n j.+1 U hU u hu T0
        hN0.1.1 hN0.1.2 r)).
Qed.

End CurrentSliceNormalBoundary.
