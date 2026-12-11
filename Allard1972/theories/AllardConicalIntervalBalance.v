(** Allard (1972), proof of 5.2(2)(b), p. 447.
    Test the signed radial distribution on a half-open annulus.
    The weighted measures give the actual integrals of t against
    the radial mass and of the cumulative mass against Lebesgue
    measure. The factor on the right is the same distributional
    constant as in the smooth-test identity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype lra ring.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity
  CompactSupportFunctionUP CumulativeIntegrationByParts LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity MeasureDensityUP
  MeasureIntegralUP MeasureIntegralAlmostEquality RadonMeasureUP RadonBorelRegularity
  SummableRealFunctionUP MeasurableFunctionUP MeasurableRealEmbedding MeasurableGraphEquivalence
  BorelRegularMeasureUP BorelFunctionUP BVCurveMeasurable PartialExtendedOrderLoci RealFiniteDensityIntegral
  ContinuousRadonDensity MeasurableFiniteRealParts.
From Allard Require Import AllardWeakTopology AllardRadialCumulativeTest AllardRadialCumulativeDensity
  AllardRadialWeightedValues AllardRadialDerivativeCumulative AllardRadialHalfOpenBorel AllardConicalSignedIntervals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalIntervalBalance.
Variables (R : realType) (k : nat) (b d : R) (beta : set (real_line_metric R) -> \bar R).
Local Notation S := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation O := [set t : S | 0 < t < b].
Local Notation mass := (@allard_closed_ray_cumulative R beta).
Local Notation radius := (fun t : S => Num.max t 0).
Local Notation mu := (measure_with_density beta (real_total_integrand radius)).
Local Notation nu := (measure_with_density L (real_total_integrand mass)).

Theorem allard_5_2_2_radial_interval_balance (r s : R) (w : S -> S) :
  open O -> is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
  (forall phi : S -> R, norm_class_all_orders hAbs hAbs setT phi -> KC phi ->
    real_function_support phi `<=` O -> radon_value mu phi - k%:R*radon_value nu phi = d*radon_value L phi) ->
  (`[r,s]%classic : set S) `<=` O -> continuous w ->
  exists I J K : R, [ /\
    is_measure_integral beta (real_total_integrand (right_half_open_integrand r s (fun t => t*w t))) I%:E,
    is_measure_integral L (real_total_integrand (right_half_open_integrand r s (fun t => mass t*w t))) J%:E,
    is_measure_integral L (real_total_integrand (right_half_open_integrand r s w)) K%:E &
    I - k%:R*J = d*K ].
Proof.
move=> open_O measure_beta radon_beta negative_null signed_identity inside continuous_w.
have measure_L := @lebesgue_scalar_is_measure R.
have [measure_mu radon_mu _ _] := allard_radial_radius_weight_laws measure_beta radon_beta negative_null.
have [measure_nu radon_nu] := allard_radial_cumulative_density_radon measure_beta radon_beta negative_null.
pose measures (j : 'I_3) := if val j == 0%N then mu else if val j == 1%N then nu else L.
pose coefficients (j : 'I_3) : R := if val j == 0%N then 1 else if val j == 1%N then -k%:R else -d.
have measure_j j : is_measure (measures j) by rewrite /measures; case: ifP=> // _; case: ifP.
have radon_j j : is_radon_measure (measures j).
  rewrite /measures; case: ifP=> // _; case: ifP=> // _; exact: allard_scalar_lebesgue_radon.
have sumE (phi : S -> R) : \sum_j coefficients j * radon_value (measures j) phi =
    radon_value mu phi - k%:R*radon_value nu phi - d*radon_value L phi.
  by rewrite !big_ord_recl big_ord0 /coefficients /measures /=; ring.
have signed phi : norm_class_all_orders hAbs hAbs setT phi -> KC phi -> real_function_support phi `<=` O ->
    \sum_j coefficients j * radon_value (measures j) phi = 0.
  move=> smooth_phi compact_phi inside_phi.
  by rewrite sumE (signed_identity phi smooth_phi compact_phi inside_phi) subrr.
have [integral_terms zero_sum] := @allard_radial_signed_interval_test_on R [the finType of 'I_3]
  measures coefficients O r s w open_O measure_j radon_j signed inside continuous_w.
pose g := right_half_open_integrand r s w.
have int_mu : is_measure_integral mu (real_total_integrand g) (radon_value mu g)%:E :=
  integral_terms (@Ordinal 3 0 erefl).
have int_nu : is_measure_integral nu (real_total_integrand g) (radon_value nu g)%:E :=
  integral_terms (@Ordinal 3 1 erefl).
have int_L : is_measure_integral L (real_total_integrand g) (radon_value L g)%:E :=
  integral_terms (@Ordinal 3 2 erefl).
have borel_g : is_borel_function (g : S -> S) := @allard_radial_half_open_borel R r s w continuous_w.
have measurable_g (rho : set S -> \bar R) : is_measure rho -> is_borel_regular_measure rho ->
    is_measure_measurable_function rho (real_total_integrand g).
  move=> measure_rho regular_rho.
  have measurable := @borel_map_measure_measurable R S S rho g measure_rho regular_rho borel_g.
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding measure_rho measurable))=> t z.
  by rewrite real_total_integrand_graph.
have continuous_radius : continuous (radius : S -> S) := @finite_real_positive_part_continuous R.
have radius_nonnegative t : 0 <= radius t by rewrite le_max lexx orbT.
have radius_positive := @continuous_radon_density_nonnegative R S beta measure_beta radius radius_nonnegative.
have mass_positive : measure_almost_everywhere L (partial_extended_nonnegative_locus (real_total_integrand mass)).
  apply: (measure_almost_everywhere_mono measure_L _ (measure_almost_everywhere_true measure_L))=> t _.
  exists (mass t)%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin; exact: (@allard_closed_ray_cumulative_nonnegative
    R beta measure_beta radon_beta negative_null t).
have transported_mu := (@real_finite_density_integral_iff R S beta mu measure_beta radius g
  (measure_with_density_laws beta _) (continuous_radon_density_measurable measure_beta radon_beta continuous_radius)
  radius_positive (measurable_g _ measure_beta (radon_borel_regular measure_beta radon_beta)) _).1 int_mu.
have transported_nu := (@real_finite_density_integral_iff R S L nu measure_L mass g
  (measure_with_density_laws L _) (allard_radial_cumulative_density_measurable measure_beta radon_beta negative_null)
  mass_positive (measurable_g _ measure_L (lebesgue_scalar_borel_regular R)) _).1 int_nu.
exists (radon_value mu g), (radon_value nu g), (radon_value L g); split=> //.
- have same : (fun t : S => g t * radius t) = right_half_open_integrand r s (fun t => t*w t).
    apply: funext=> t; rewrite /g /right_half_open_integrand; case: ifP=> //= bounds; last by rewrite mul0r.
    have /andP [rt ts] := bounds.
    have in_interval : (`[r,s]%classic : set S) t by rewrite /= in_itv /= (ltW rt) ts.
    have /andP [t0 _] := inside t in_interval.
    by rewrite (max_l (ltW t0)) mulrC.
  by rewrite -same.
- have same : (fun t : S => g t * mass t) = right_half_open_integrand r s (fun t => mass t*w t).
    apply: funext=> t; rewrite /g /right_half_open_integrand.
    by case: ifP=> _; [rewrite mulrC | rewrite mul0r].
  by rewrite -same.
- rewrite sumE in zero_sum; lra.
Qed.

End ConicalIntervalBalance.
