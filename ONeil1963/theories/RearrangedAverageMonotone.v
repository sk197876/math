(** O'Neil (1963), Definition 1.2, p. 130. The average of the
    decreasing rearrangement decreases with the interval length. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci ExtendedRealOrderTopology MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureUpperIntegralMonotone MeasureTotalPositiveScale FiniteWeightTruncationAlgebra LebesgueScalarMeasure.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageLevels.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverageMonotone.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).
Local Notation average := (@oneil_1_2_rearranged_average R X mu f).
Local Notation level t := (fun a : R => (if 0 < a then Order.min t%:E (distribution a) else 0%E : extended_real_line R)).
Local Notation scaled t := (fun a : R => ((t^-1)%:E * level t a)%E).

Theorem oneil_1_2_rearranged_average_antitone (s t : R) :
  is_measure mu -> (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  0 < s -> s <= t -> (average t <= average s)%E.
Proof.
move=> measure_mu measurable s0 st.
have t0 := lt_le_trans s0 st.
have M := lebesgue_scalar_is_measure R.
have value r (r0 : 0 < r) :=
  (@oneil_1_2_rearranged_average_from_distribution R X mu f r (r%:E * average r)%E measure_mu measurable r0).2 erefl.
have integral r (r0 : 0 < r) : is_measure_integral Leb (partial_function_total (scaled r)) (average r).
  have inv0 : 0 < r^-1 by rewrite invr_gt0.
  have I := @measure_total_positive_scale_integral R R Leb M (level r) (r^-1) _ inv0 (value r r0).
  by rewrite muleA -EFinM mulVf ?gt_eqF // mul1e in I.
have compare r (r0 : 0 < r) a : 0 < a -> scaled r a = Order.min (1:R)%:E ((r^-1)%:E * distribution a)%E.
  move=> a0; rewrite a0 muleC (@finite_nonnegative_weight_minmax R _ _ (r^-1) ltac:(by rewrite invr_ge0 ltW)).1.
  by rewrite -EFinM mulfV ?gt_eqF // (muleC (distribution a) (r^-1)%:E).
have pointwise a : (scaled t a <= scaled s a)%E.
  case: (pselect (0 < a))=> a0; last by have /negP off := a0; rewrite (negbTE off) !mule0.
  rewrite (compare t t0 a a0) (compare s s0 a a0).
  rewrite le_min.
  apply/andP; split; first by rewrite ge_min lexx.
  have clipped : (Order.min (1:R)%:E ((t^-1)%:E * distribution a)%E <= ((t^-1)%:E * distribution a))%E.
    by rewrite ge_min lexx orbT.
  apply: le_trans clipped _.
  apply: lee_wpmul2r; first exact: measure_nonnegative measure_mu _.
  by rewrite lee_fin (@lef_pV2 R _ _ t0 s0).
have order : measure_almost_everywhere Leb (partial_extended_le_locus (partial_function_total (scaled t))
    (partial_function_total (scaled s))).
  apply: (@measure_almost_everywhere_mono R R Leb M _ _ _ (measure_almost_everywhere_true M)).
  move=> a _; exists (scaled t a), (scaled s a); split; first reflexivity.
  split; first reflexivity.
  exact: pointwise.
have estimate := @measure_upper_integral_monotone R R Leb M _ _ order.
by rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) (integral t t0).2.1)
  (measure_upper_integral_unique (measure_upper_integral_specification _ _) (integral s s0).2.1) in estimate.
Qed.

End RearrangedAverageMonotone.
