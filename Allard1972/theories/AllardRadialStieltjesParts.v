(** Allard (1972), proof of 5.1(1), p. 445.
    Integration by parts with a right-continuous
    Stieltjes cumulative function and a continuous
    signed first factor. Use the two nonnegative
    Stieltjes measures of the first factor separately. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology ring.
From Federer Require Import RealMetricBackground MeasureUP RadonMeasureUP
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  CumulativeFunctionPairUP CumulativeIntegrationByParts
  RadonCumulativeIntegrationByParts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem allard_radial_stieltjes_parts (R : realType)
    (positive negative beta : set R^o -> \bar R)
    (a b : R) (f_positive f_negative g : R -> R) :
  is_measure positive -> is_measure negative -> is_measure beta ->
  is_radon_measure positive -> is_radon_measure negative -> is_radon_measure beta ->
  a <= b ->
  is_cumulative_function_pair positive beta a b f_positive g ->
  is_cumulative_function_pair negative beta a b f_negative g ->
  exists I J_positive J_negative : R,
    [ /\ is_measure_integral beta (real_total_integrand
        (right_half_open_integrand a b (fun t => f_positive t - f_negative t))) I%:E,
      is_measure_integral positive (real_total_integrand
        (left_half_open_integrand a b g)) J_positive%:E,
      is_measure_integral negative (real_total_integrand
        (left_half_open_integrand a b g)) J_negative%:E &
      I + (J_positive - J_negative) =
        (f_positive b - f_negative b) * g b - (f_positive a - f_negative a) * g a ].
Proof.
move=> measure_positive measure_negative measure_beta radon_positive radon_negative radon_beta
  ordered cumulative_positive cumulative_negative.
have [I_positive [J_positive [integral_positive [integral_g_positive parts_positive]]]] :=
  @radon_cumulative_integration_by_parts R positive beta measure_positive measure_beta
    radon_positive radon_beta a b f_positive g ordered cumulative_positive.
have [I_negative [J_negative [integral_negative [integral_g_negative parts_negative]]]] :=
  @radon_cumulative_integration_by_parts R negative beta measure_negative measure_beta
    radon_negative radon_beta a b f_negative g ordered cumulative_negative.
exists (I_positive-I_negative), J_positive, J_negative; split=> //.
- have difference := @real_total_integral_subtract R R^o beta measure_beta _ _
    I_positive I_negative integral_positive integral_negative.
  have subtraction t :
      right_half_open_integrand a b (fun u => f_positive u - f_negative u) t =
      right_half_open_integrand a b f_positive t - right_half_open_integrand a b f_negative t.
    by rewrite /right_half_open_integrand; case: ifP=> // _; rewrite subrr.
  rewrite (funext subtraction).
  exact: difference.
- have -> : (f_positive b - f_negative b) * g b - (f_positive a - f_negative a) * g a =
      (f_positive b * g b - f_positive a * g a) -
        (f_negative b * g b - f_negative a * g a) by ring.
  by rewrite -parts_positive -parts_negative; ring.
Qed.
