(** Allard (1972), proof of 5.2(2)(b), p. 447.
    Apply distributional constancy to the difference
    of the measure with radial weight t and the
    Lebesgue measure with weight k times the cumulative
    mass. The derivative identity is the radial
    first-variation test of the angular cut. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra ring.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity NormDifferentialUP
  NormHigherCurveDerivativeUP CompactSupportFunctionUP CompactSupportProducts
  MeasureUP MeasureBasic MeasureDensity MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP
  SummableRealFunctionUP SummableRealArithmetic LebesgueScalarMeasure.
From Allard Require Import AllardWeakTopology AllardRadialCompactParts AllardRadialCumulativeTest
  AllardRadialCumulativeDensity AllardRadialWeightedValues AllardConicalRadialBalance
  AllardConicalSignedDistribution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalRadialDistribution.
Variables (R : realType) (k : nat) (b : R).
Local Notation S := (real_line_metric R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation O := [set t : S | 0 < t < b].
Variable beta : set S -> \bar R.
Local Notation mass := (@allard_closed_ray_cumulative R beta).
Local Notation mu := (measure_with_density beta (real_total_integrand (fun t : S => Num.max t 0))).
Local Notation nu := (measure_with_density L (real_total_integrand mass)).

Theorem allard_5_2_2_radial_signed_constant :
  0 < b -> is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
  (forall (theta derivative : R^o -> R^o), norm_class_all_orders hAbs hAbs setT theta ->
    KC theta -> KC derivative -> real_function_support theta `<=` O ->
    (forall t, has_norm_differential abs abs setT theta t (@scalar_coefficient_linear_map R R^o (derivative t))) ->
    radon_value beta (fun t : S => t*derivative t+k%:R*theta t) = 0) ->
  exists d : R, forall phi : R^o -> R^o, norm_class_all_orders hAbs hAbs setT phi ->
    KC phi -> real_function_support phi `<=` O ->
    radon_value mu phi - k%:R*radon_value nu phi = d*radon_value L phi.
Proof.
move=> b0 measure_beta radon_beta negative_null stationary.
have [measure_mu radon_mu _ value_mu] := allard_radial_radius_weight_laws measure_beta radon_beta negative_null.
have [measure_nu radon_nu] := allard_radial_cumulative_density_radon measure_beta radon_beta negative_null.
pose measures (j : 'I_2) := if val j == 0%N then mu else nu.
pose coeff (j : 'I_2) : R := if val j == 0%N then 1 else -k%:R.
have measure_j j : is_measure (measures j) by rewrite /measures; case: ifP.
have radon_j j : is_radon_measure (measures j) by rewrite /measures; case: ifP.
have test_values phi :
    \sum_(j : 'I_2) coeff j * radon_value (measures j) phi =
    radon_value mu phi - k%:R*radon_value nu phi.
  by rewrite !big_ord_recl big_ord0 /coeff /measures /=; ring.
have deriv_zero theta derivative : norm_class_all_orders hAbs hAbs setT theta ->
    KC theta -> KC derivative -> real_function_support theta `<=` O ->
    (forall t, has_norm_differential abs abs setT theta t (@scalar_coefficient_linear_map R R^o (derivative t))) ->
    \sum_(j : 'I_2) coeff j * radon_value (measures j) derivative = 0.
  move=> smooth_theta compact_theta compact_derivative theta_O differential_theta.
  have [lo [hi [ordered off_lo off_hi]]] := allard_radial_compact_endpoints compact_theta compact_derivative.
  have integral := @allard_5_2_2_radial_distribution_balance R k beta theta derivative lo hi
    measure_beta radon_beta negative_null ordered smooth_theta compact_theta compact_derivative differential_theta
    off_lo off_hi (stationary theta derivative smooth_theta compact_theta compact_derivative theta_O differential_theta).
  have weighted := allard_radial_cumulative_density_value measure_beta radon_beta negative_null compact_derivative.
  have scaled := real_total_integral_scale (@lebesgue_scalar_is_measure R) k%:R weighted.
  have align : (fun t : S => k%:R * (mass t * derivative t)) =
      (fun t : S => k%:R * mass t * derivative t).
    by apply: funext=> t; rewrite mulrA.
  rewrite align in scaled.
  have same := EFin_inj (measure_integral_unique scaled integral).
  have value := radon_valueP (value_mu derivative compact_derivative).
  by rewrite test_values same value subrr.
have [d identity] := @allard_5_2_2_radial_distribution_constant R [the finType of 'I_2]
  measures coeff 0 b b0 measure_j radon_j deriv_zero.
exists d=> phi smooth_phi compact_phi phi_O.
by rewrite -test_values; exact: identity phi smooth_phi compact_phi phi_O.
Qed.

End ConicalRadialDistribution.
