(** Allard (1972), proof of 5.1(1), p. 445.
    The cumulative derivative measures for a smooth
    test profile recover its actual primitive. Use
    the endpoint form of Federer 2.9.20 and 2.9.24. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground CurveArcLength LipschitzCurveVariation
  RealAbsoluteContinuityUP MetricCurveAbsoluteContinuityBasic ScalarIntervalLipschitzAbsoluteContinuity
  NormDifferentialUP NormHigherCurveDerivativeUP RealCurvePolynomialDerivatives
  RealDerivativeRepresentative ACDerivativePrimitiveDensity LebesgueScalarMeasure
  MeasureSubsetIntegral SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem allard_radial_actual_derivative_primitive (R : realType)
    (theta derivative : R^o -> R^o) (L a b : R) :
  0 <= L -> (forall x y, `|theta x-theta y| <= L * `|x-y|) ->
  (forall x, has_norm_differential (fun t : R^o => `|t|) (fun t : R^o => `|t|)
    setT theta x (scalar_coefficient_linear_map (derivative x))) ->
  a < b -> forall t : R, a <= t -> t <= b ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,t]
    (real_total_integrand derivative) (theta t-theta a)%:E.
Proof.
move=> nonnegative_L lipschitz_theta differential_theta ordered t lower upper.
have variation : curve_locally_finite_variation (theta : R -> real_line_metric R).
  apply: (@lipschitz_curve_locally_finite_variation R (real_line_metric R) theta L).
  by move=> x y; rewrite real_line_metric_distanceE; exact: lipschitz_theta.
have continuous_interval : is_absolutely_continuous_real_curve theta a b.
  apply: (metric_absolute_continuity_real_agreement _ _ _).1.
  apply: (@scalar_interval_lipschitz_absolute_continuity R theta L a b nonnegative_L).
  by move=> x y _ _; exact: lipschitz_theta.
have primitive := @absolutely_continuous_derivative_primitive_density R theta a b
  variation ordered continuous_interval a t (lexx a) lower upper.
have -> : derivative = real_derivative_representative theta.
  apply: funext=> x; symmetry; apply: real_derivative_representative_value.
  exact: real_curve_derivative_from_differential (differential_theta x).
exact: primitive.
Qed.
