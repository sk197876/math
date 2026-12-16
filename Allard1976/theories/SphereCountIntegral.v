(** Allard and Almgren (1976), Section 3, equation (6), p. 90.
    Integrate the sphere count using Federer's representation
    of the continuous part of the radial pushforward. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval.
From Federer Require Import RealMetricBackground CoveringFamilyUP MetricClosedBalls PositiveRadiusLimits ExtendedRealOrderTopology
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward MeasureRestriction
  MeasureDerivationContext MeasureDerivates ScalarIntervalDerivationContext DerivationExistence DerivationIntegral
  AbsoluteContinuousPart MeasureNonnegativeIntegral MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison MeasureSubsetIntegral
  BorelRegularMeasureUP BorelRegularRestriction CompactFiniteMeasurePushforward
  NormMetricScaleContinuity MetricPairDistance MeasurableFunctionUP MeasurableZeroExtension PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci ZeroExtensionNonnegative NonnegativeSum LebesgueScalarMeasure EuclideanLebesgueBoxes.
From Allard1976 Require Import SphereCountRadialDerivate SphereExtendedCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphereCountIntegral.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (a : X).
Local Notation Y := (real_line_metric R).
Local Notation radius := (fun x : X => (mdist a x : Y)).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation psi := (measure_pushforward radius mu).
Local Notation V := (@scalar_nondegenerate_interval_relation R).
Local Notation derivative := (measure_derivate psi L V).
Local Notation B y h := (@metric_open_ball R X y h).
Local Notation scaled A h := ((mu A * (2*h)^-1%:E)%E).
Variable S : Y -> set X.
Local Notation count r := (nonnegative_sum (S r) (fun _ => 1%E)).
Local Notation F := (partial_function_total (fun r : Y => (count r : extended_real_line R))).

Theorem allard_almgren_3_6_sphere_count_integral (s : R) :
  is_measure mu -> is_derivation_measure psi ->
  (forall y h, measure_measurable mu (B y h)) ->
  (forall r x, S r x -> radius x = r) ->
  (forall r x, S r x -> (1 <= positive_radius_lower_limit (fun h => scaled (B x h) h))%E) ->
  is_measure_measurable_function L F -> (mu (B a s) < +oo)%E ->
  exists w : R, is_measure_subset_integral L (`]0,s[%classic) F w%:E /\
    (0 <= w%:E <= mu (B a s))%E.
Proof.
move=> measure_mu derivation_psi measured_ball on_sphere density measured_count finite_mass.
pose I := (`]0,s[%classic : set Y).
have measured_I : measure_measurable L I := lebesgue_scalar_open_interval_measurable _ _.
have F0 : measure_almost_everywhere L (partial_extended_nonnegative_locus F).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> r _.
  exists (count r); split; first by [].
  exact: nonnegative_sum_nonnegative.
pose G := partial_function_zero_extension (0 : extended_real_line R) I F.
have measured_G := @measurable_zero_extension R Y (extended_real_line R) L LM 0%E I F measured_I measured_count.
have G0 := @zero_extension_nonnegative_almost R Y L LM I F F0.
have [int_G value0] := @nonnegative_measurable_function_integral R Y L LM G measured_G G0.
have derivative_values := @federer_2_9_5 R Y L psi V (scalar_interval_derivation_context R) derivation_psi.
have count_below : measure_almost_everywhere L (partial_extended_le_locus G
    (partial_function_zero_extension 0%E I derivative)).
  apply: (measure_almost_everywhere_mono LM _ derivative_values)=> r [z [value [z0 finite_z]]].
  case: (pselect (I r))=> r_I.
  - exists (count r),z; split.
    + by rewrite /G partial_function_zero_extension_on.
    split; first by rewrite partial_function_zero_extension_on.
    have z_fin : z \is a fin_num by rewrite (ge0_fin_numE z0).
    rewrite -(fineK z_fin).
    apply: (@allard_almgren_3_6_count_below_radial_derivate R X mu a (S r) r (fine z)
      measure_mu measured_ball (on_sphere r) (density r)).
    by rewrite fineK.
  exists 0%E,0%E.
  by rewrite /G !partial_function_zero_extension_off.
have [_ int_D] := @federer_2_9_7 R Y L psi V I (scalar_interval_derivation_context R) derivation_psi measured_I.
have below := @measure_integral_monotone R Y L LM _ _ _ _ int_G int_D count_below.
have continuous_below : (measure_continuous_part psi L I <= psi I)%E.
  exact: (@measure_continuous_part_le R Y psi L LM (derivation_measure_borel_regular derivation_psi) I).
have psi_below : (psi I <= mu (B a s))%E.
  apply: (measure_mono measure_mu)=> y.
  change (I (radius y) -> mdist a y < s).
  by rewrite /I set_itvoo=> /andP[_ high].
have estimate := le_trans below (le_trans continuous_below psi_below).
have finite : measure_lower_integral L G \is a fin_num.
  rewrite (ge0_fin_numE value0).
  exact: le_lt_trans estimate finite_mass.
exists (fine (measure_lower_integral L G)); rewrite fineK //.
by split=> //; rewrite value0 estimate.
Qed.

End SphereCountIntegral.

Section CompactSphereCountIntegral.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (a : X) (K S : set X).
Local Notation Y := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation B y h := (@metric_open_ball R X y h).
Local Notation radius := (fun x : X => (mdist a x : Y)).
Local Notation fibre r := (S `&` [set x : X | radius x = r]).
Local Notation F := (partial_function_total
  (fun r : Y => (nonnegative_sum (fibre r) (fun _ => (1:R)%:E) : extended_real_line R))).
Local Notation nu := (measure_restrict mu K).

Theorem allard_almgren_3_6_compact_sphere_count_integral (s : R) :
  is_measure mu -> is_borel_regular_measure mu -> compact K -> (mu K < +oo)%E -> compact S ->
  (forall r x, fibre r x ->
    (1 <= positive_radius_lower_limit (fun h => (nu (B x h) * (2*h)^-1%:E)%E))%E) ->
  exists w : R, is_measure_subset_integral L (`]0,s[%classic) F w%:E /\
    (0 <= w%:E <= nu (B a s))%E.
Proof.
move=> measure_mu regular_mu compact_K finite_K compact_S density.
have continuous_radius : continuous radius.
  apply: (@metric_fixed_lipschitz_continuous R X Y _ 1 ler01)=> x y.
  change (`|mdist a x-mdist a y| <= 1*mdist x y).
  have h := metric_pair_distance_change_bound a x a y.
  by rewrite mdistxx add0r in h; rewrite mul1r.
have [measure_psi [regular_psi finite_psi]] := @compact_finite_continuous_pushforward R X Y mu
  measure_mu regular_mu K radius (@metric_hausdorff R Y) compact_K finite_K continuous_radius.
have derivation_psi : is_derivation_measure (measure_pushforward radius nu).
  constructor=> // A _.
  exact: le_lt_trans (measure_mono measure_psi (subsetT A)) finite_psi.
have measure_nu := measure_restrict_is_measure measure_mu K.
have measured_ball x h : measure_measurable nu (B x h).
  apply: measure_restrict_measurable.
  exact: (borel_regular_open_measurable regular_mu (metric_open_ball_open x h)).
have measured_count := @allard_almgren_3_6_actual_sphere_count_measurable R X S a compact_S.
have finite_ball : (nu (B a s) < +oo)%E.
  apply: le_lt_trans _ finite_K.
  exact: (@measure_mono R X mu measure_mu (K `&` B a s) K (fun x hx => hx.1)).
exact: (@allard_almgren_3_6_sphere_count_integral R X nu a (fun r => fibre r) s measure_nu derivation_psi
  measured_ball (fun r x hx => hx.2) density measured_count finite_ball).
Qed.

End CompactSphereCountIntegral.
