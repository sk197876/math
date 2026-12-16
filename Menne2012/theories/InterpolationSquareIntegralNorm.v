(** Menne (2012), proof of Lemma 6.1 when the output exponent is two.
    Express the square integral of the deviation as the scalar L2 norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP MeasurableFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SummableRealFunctionUP RealPower RealPowerContinuity
  PowerCoverDensityScalars.
From GT2001 Require Import PotentialLpHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationSquareIntegralNorm.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Local Notation Y := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation measurable v := (@is_measure_measurable_function R X Y mu (total_scalar_function v)).

Lemma menne_6_1_ltwo_from_square_integral (v : X -> R) (w : R) :
  is_measure mu -> measurable v -> 0 <= w ->
  is_measure_integral mu (real_total_integrand (fun x => (v x)^+2)) w%:E ->
  total_scalar_lp mu (2:R)%:E v /\
    finite_total_scalar_lp_norm mu (2:R)%:E v = real_power w (2:R)^-1.
Proof.
move=> measure_mu measurable w0 square_integral.
have hp : 1 <= (2:R) by rewrite ler1n.
have square : (fun x => real_power `|v x| 2) = (fun x => (v x)^+2).
  by apply: funext=> x; rewrite real_power_two // -normrX ger0_norm ?sqr_ge0.
have power_integral : is_measure_integral mu (real_total_integrand (fun x => real_power `|v x| 2)) w%:E.
  by rewrite square.
exact (@gt_scalar_lp_of_power R X mu measure_mu (2:R) v w hp w0 measurable power_integral).
Qed.

Lemma menne_6_1_ltwo_from_square_bound (v : X -> R) (w c C b p : R) :
  is_measure mu -> measurable v ->
  0 <= w -> 0 <= c -> 0 <= C -> 0 <= b -> 0 < p ->
  is_measure_integral mu (real_total_integrand (fun x => (v x)^+2)) w%:E ->
  w <= c^+2*(C^+2*real_power (real_power b p) (2/p)) ->
  total_scalar_lp mu (2:R)%:E v /\ finite_total_scalar_lp_norm mu (2:R)%:E v <= c*C*b.
Proof.
move=> measure_mu measurable w0 c0 C0 b0 p0 integral bound.
have [membership value] := menne_6_1_ltwo_from_square_integral measure_mu measurable w0 integral.
split=> //; rewrite value.
have exponent : p*(2/p) = 2 by rewrite mulrCA divff ?gt_eqF // mulr1.
have square : real_power (real_power b p) (2/p) = b^+2.
  by rewrite real_power_positive_iterate ?divr_gt0 // exponent real_power_two.
rewrite square -!exprMn mulrA in bound.
have inv_two0 : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
have roots := @real_power_monotone R _ _ (2:R)^-1 w0 bound inv_two0.
have product0 := mulr_ge0 (mulr_ge0 c0 C0) b0.
have inverse : (2:R)^-1 = 1/2 by rewrite mul1r.
have root : real_power ((c*C*b)^+2) (2:R)^-1 = c*C*b.
  by rewrite inverse real_power_square_half // real_power_one_exponent.
by rewrite root in roots.
Qed.

End InterpolationSquareIntegralNorm.
