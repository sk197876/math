(** Allard (1972), proof of 5.2(2)(b), p. 447.
    For the radial measure of a cone cut, integration by
    parts changes the radial first-variation identity into
    the vanishing derivative of Allard's scalar distribution
    t d beta - k beta([0,t]) dt. The support of the test stays
    in the positive radial interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormRegularity
  NormDifferentialUP NormHigherCurveDerivativeUP RealMetricBackground
  MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP LebesgueScalarMeasure
  CompactSupportFunctionUP CompactSupportFunctionLattice SummableRealFunctionUP SummableRealArithmetic.
From Allard Require Import AllardWeakTopology AllardRadialCumulativeMeasures AllardRadialCumulativeTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalRadialBalance.
Variables (R : realType) (k : nat).
Local Notation S := (real_line_metric R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation N := (fun t : R^o => `|t|).
Local Notation C := (@allard_closed_ray_cumulative R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Variable beta : set S -> \bar R.

Theorem allard_5_2_2_radial_distribution_balance (theta derivative : R^o -> R^o) (a b : R) :
  is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
  a < b -> norm_class_all_orders hAbs hAbs setT theta -> KC theta -> KC derivative ->
  (forall t, has_norm_differential N N setT theta t (@scalar_coefficient_linear_map R R^o (derivative t))) ->
  (forall t : R, t <= a -> theta t = 0 /\ derivative t = 0) ->
  (forall t : R, b <= t -> theta t = 0 /\ derivative t = 0) ->
  radon_value beta (fun t : S => t*derivative t + k%:R*theta t) = 0 ->
  is_measure_integral Leb (real_total_integrand (fun t : S => k%:R*(C beta t)*derivative t))
    (radon_value beta (fun t : S => t*derivative t))%:E.
Proof.
move=> measure_beta radon_beta negative_null ab smooth_theta compact_theta compact_derivative
  differential_theta off_left off_right radial_stationary.
have transport := @allard_radial_cumulative_test_integral R beta theta derivative a b
  measure_beta radon_beta negative_null ab smooth_theta compact_theta differential_theta off_left off_right.
have scaled := real_total_integral_scale (@lebesgue_scalar_is_measure R) k%:R transport.
have compact_product : KC (fun t : S => t*derivative t).
  split.
  - move=> t; exact (@continuousM R S id derivative t cvg_id (compact_derivative.1 t)).
  - by apply: (compact_support_unary_operation compact_derivative.2)=> t ->; rewrite mulr0.
have value := radon_value_add measure_beta radon_beta compact_product
  (compactly_supported_real_scale k%:R compact_theta).
rewrite (radon_value_scale k%:R measure_beta radon_beta compact_theta) radial_stationary in value.
have coefficient : -k%:R*radon_value beta theta = radon_value beta (fun t : S => t*derivative t) by lra.
have integrands : (fun t : S => k%:R*(C beta t*derivative t)) =
    (fun t : S => k%:R*C beta t*derivative t).
  by apply: funext=> t; rewrite mulrA.
by rewrite integrands mulrN -mulNr coefficient in scaled.
Qed.

End ConicalRadialBalance.
