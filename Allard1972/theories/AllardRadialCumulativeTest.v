(** Allard (1972), proof of 5.1(1), p. 445.
    Integration by parts changes a compact radial
    test against a Stieltjes measure into its derivative
    against the actual closed-ray cumulative function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity NormDifferentialUP
  NormHigherCurveDerivativeUP CompactSupportFunctionUP LebesgueScalarMeasure
  MeasureUP RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP.
From Allard Require Import AllardWeakTopology AllardRadialDerivativePrimitive
  AllardRadialScalarRegularity AllardRadialCompactParts AllardRadialCumulativeFiniteness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialCumulativeTest.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).

Definition allard_closed_ray_cumulative (beta : set S -> \bar R) (t : R) : R :=
  fine (beta [set x : S | x <= t]).

Theorem allard_radial_cumulative_test_integral (beta : set S -> \bar R)
    (theta derivative : R^o -> R^o) (a b : R) :
  is_measure beta -> is_radon_measure beta -> beta [set x : S | x < 0] = 0%E ->
  a < b -> norm_class_all_orders hAbs hAbs setT theta -> KC theta ->
  (forall x, has_norm_differential abs abs setT theta x (coef (derivative x))) ->
  (forall t : R, t <= a -> theta t = 0 /\ derivative t = 0) ->
  (forall t : R, b <= t -> theta t = 0 /\ derivative t = 0) ->
  is_measure_integral (@lebesgue_scalar_measure R) (real_total_integrand
    (fun t : S => allard_closed_ray_cumulative beta t * derivative t)) (-radon_value beta theta)%:E.
Proof.
move=> measure_beta radon_beta negative_null ordered smooth_theta compact_theta differential_theta
  off_left off_right.
have [compact_derivative [M [positive_M _ lipschitz_theta]]] :=
  allard_radial_compact_scalar_bounds smooth_theta compact_theta differential_theta.
have primitive := @allard_radial_actual_derivative_primitive R theta derivative M a b
  (ltW positive_M) lipschitz_theta differential_theta ordered.
have cumul t : beta [set x : S | x <= t] = (allard_closed_ray_cumulative beta t)%:E :=
  (@allard_radial_cumulative_finite R beta measure_beta radon_beta negative_null t).1.
have [I [J [integral_I integral_J relation]]] :=
  @allard_radial_compact_parts R theta derivative beta a b (allard_closed_ray_cumulative beta)
    measure_beta radon_beta (ltW ordered) compact_derivative.1 off_left off_right primitive
    (fun t _ _ => cumul t).
have -> := @radon_valueP R S beta theta I integral_I.
have <- : J = -I by apply: (addIr I); rewrite addrC relation addNr.
exact: integral_J.
Qed.

End RadialCumulativeTest.
