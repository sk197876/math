(** Menne (2010), proof of Lemma 3.15(6), p. 398, and
    Menne (2012), proof of Lemma 5.7(8), p. 35. A family of
    disjoint balanced balls has at most twice the volume of the
    missing base set. Substitute this bound in the norm estimate
    for the step function of twice the selected radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasureLpNorm MeasureExponentDomain
  RealNormUP NormMetric TotalScalarLpUP RealPower RealPowerDivision
  RealPowerSuccessor RealPowerExponentOrder.
From Menne2010 Require Import HeightLayerNorm.
From Menne2012 Require Import Approximation315HeightStep.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightStepBound.
Variables (R : realType) (Y I0 : choiceType) (n : nat).
Variable nu : set Y -> \bar R.
Variables (I : set I0) (B : I0 -> set Y) (t : I0 -> R).
Local Notation U := (\bigcup_(i in I) B i).
Local Notation meas u := (@is_measure_measurable_function R Y
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  nu (total_scalar_function u)).

Theorem menne_3_15_height_balanced_step (omega p delta b : R) :
  is_measure nu -> (0 < n)%N -> 0 < omega -> 1 <= p -> 0 <= delta -> 0 <= b <= 2*delta ->
  countable I ->
  (forall i, I i -> measure_measurable nu (B i)) ->
  (forall i j, I i -> I j -> i != j -> forall y, B i y -> B j y -> False) ->
  (forall i, I i -> 0 <= t i) ->
  nu U = b%:E ->
  (forall i, I i -> nu (B i) = (omega*(t i)^+n)%:E) ->
  exists u : Y -> R, meas u /\ (forall y, 0 <= u y) /\
    (forall i y, I i -> B i y -> u y = 2*t i) /\
    (total_scalar_lp_norm nu p%:E u <=
      (8*(real_power omega (n%:R)^-1)^-1*real_power delta (p^-1+(n%:R)^-1))%:E)%E.
Proof.
move=> measure_nu n0 omega0 p1 delta0 /andP [b0 b_le] count_I meas_B disjoint t0 vol_U vol_B.
have [u [u0 [on_ball [outside preimages]]]] :=
  @menne_3_15_height_step R Y I0 nu measure_nu I B t count_I meas_B disjoint t0.
have measurable_u : meas u.
  split; first by rewrite /total_scalar_function partial_function_total_domain; exact: measure_almost_everywhere_true.
  by move=> A _; rewrite /total_scalar_function partial_function_total_preimage; exact: preimages.
exists u; split=> //; split=> //; split=> //.
have [a [integral norm_a]] := @menne_nonnegative_height_norm_integral R Y nu u p measure_nu p1 measurable_u u0.
rewrite /total_scalar_lp_norm /measure_exponent_norm norm_a.
have estimate := @menne_3_15_height_step_lp R Y I0 nu measure_nu I B t count_I meas_B t0
  n omega b p u a n0 omega0 b0 p1 vol_U vol_B on_ball outside integral.
apply: le_trans estimate _; rewrite lee_fin.
have p0 := lt_le_trans ltr01 p1.
have nR0 : 0 < (n%:R : R) by rewrite ltr0n.
have p_inv0 : 0 < p^-1 by rewrite invr_gt0.
have n_inv0 : 0 < (n%:R : R)^-1 by rewrite invr_gt0.
have one_p : p^-1 <= 1 by rewrite invf_le1.
have one_n : (n%:R : R)^-1 <= 1 by rewrite invf_le1 ?ler1n.
have omega_inv0 : 0 <= (real_power omega (n%:R)^-1)^-1 by rewrite invr_ge0 real_power_nonnegative.
have two_power e : e <= 1 -> real_power (2:R) e <= 2.
  move=> e1; have h := @real_power_exponent_order_above_one R 2 e 1 (ler1n R 2) e1.
  by move: h; rewrite real_power_one_exponent ?ler0n.
have bound e : 0 < e -> e <= 1 -> real_power b e <= 2*real_power delta e.
  move=> e0 e1; apply: le_trans (real_power_monotone b0 b_le e0) _.
  rewrite (@real_power_product R 2 delta e (ler0n R 2) delta0).
  exact: (ler_wpM2r (real_power_nonnegative delta e) (two_power e e1)).
have compare := ler_pM (real_power_nonnegative b (n%:R)^-1)
  (real_power_nonnegative b p^-1) (bound (n%:R)^-1 n_inv0 one_n) (bound p^-1 p_inv0 one_p).
have delta_powers : real_power delta (n%:R)^-1 * real_power delta p^-1 =
    real_power delta (p^-1+(n%:R)^-1).
  have [->|delta_ne] := eqVneq delta 0.
  - by rewrite !real_power_zero_base ?gt_eqF ?(addr_gt0 p_inv0 n_inv0) ?mul0r.
  - have pos : 0 < delta by rewrite lt_neqAle eq_sym delta_ne delta0.
    by rewrite real_power_add_exponents_positive // mulrC.
rewrite real_power_division //.
have comparison := ler_wpM2l (mulr_ge0 (ler0n R 2) omega_inv0) compare.
have -> : 2*(real_power b (n%:R)^-1*(real_power omega (n%:R)^-1)^-1)*real_power b p^-1 =
    2*(real_power omega (n%:R)^-1)^-1*(real_power b (n%:R)^-1*real_power b p^-1) by ring.
apply: le_trans comparison _.
rewrite -delta_powers.
have -> : 2*(real_power omega (n%:R)^-1)^-1*(
    (2*real_power delta (n%:R)^-1)*(2*real_power delta p^-1)) =
    8*(real_power omega (n%:R)^-1)^-1*(real_power delta (n%:R)^-1*real_power delta p^-1) by ring.
exact: lexx.
Qed.

End HeightStepBound.
