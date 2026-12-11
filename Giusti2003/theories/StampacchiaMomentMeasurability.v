(** Giusti (2003), Theorem 2.14, p. 67.
    A finite positive power integral supplies measurability of the
    length field by taking the positive root of the integrand. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RealMetricBackground
  RealTotalMeasurabilityProjection RealPower RealPowerContinuity.
From Giusti2003 Require Import MarcinkiewiczMeasurableCuts.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_2_14_measurable_length_from_power (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hMu : is_measure mu) (g : X -> R) (p b : R) :
  0 < p -> (forall x, 0 <= g x) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (g x) p)) b%:E ->
  is_measure_measurable_function mu (partial_function_total (g : X -> real_line_metric R)).
Proof.
move=> hp hg hI.
have hi : 0 < p^-1 by rewrite invr_gt0.
have hP := @real_total_measurability_projection R X mu hMu _ hI.1.
have h := @giusti_marcinkiewicz_abs_power R X mu hMu _ p^-1 hi hP.
have e : (fun x => (real_power `|real_power (g x) p| p^-1 : real_line_metric R)) = g.
  apply: funext=> x; rewrite ger0_norm; last exact: real_power_nonnegative.
  have he := @real_power_inverse_power R (g x) p^-1 (hg x) hi.
  by rewrite invrK in he.
by rewrite e in h.
Qed.
