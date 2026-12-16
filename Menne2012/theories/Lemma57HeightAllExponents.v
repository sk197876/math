(** Menne (2012), proof of Lemma 5.7(8), p. 35. Combine
    the finite-exponent height bounds with their limit at
    infinity. The same coefficient serves every exponent
    in the statement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasurableFunctionUP
  TotalScalarLpUP MeasureExponentDomain MeasureEssentialNorm RealNormUP NormMetric
  MeasureAlmostUP RealPower ExtendedPositivePower.
From Menne2012 Require Import HeightBoundedNorm Lemma57HeightInfinity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightAllExponents.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (d : X -> R) (g : Y -> R) (a delta beta : R).
Local Notation meas Z rho h := (@is_measure_measurable_function R Z
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  rho (total_scalar_function h)).
Local Notation Lp mu h e := (total_scalar_lp_norm mu e h).

Theorem menne2012_5_7_8_all_of_finite (M : R) :
  is_measure mu -> is_measure nu -> 0 < a -> 0 <= delta -> 0 < beta ->
  meas X mu d -> meas Y nu g -> (nu setT < +oo)%E -> 0 <= M ->
  measure_almost_everywhere nu [set y | 0 <= g y <= M] -> (forall y, 0 <= g y) ->
  (forall p, 1 <= p -> (Lp mu d p%:E <= a%:E*(Lp nu g p%:E+(real_power delta (p^-1+beta))%:E))%E) ->
  forall p : \bar R, (1 <= p)%E ->
    let inverse := match p with EFin s => s^-1 | _ => 0 end in
    (Lp mu d p <= a%:E*(Lp nu g p+extended_positive_power delta%:E (inverse+beta)))%E.
Proof.
move=> measure_mu measure_nu a0 delta0 beta0 d_meas g_meas finite_nu M0 bounded g0 finite_bound.
case=> [p| |]; last by [].
- by rewrite lee_fin /extended_positive_power; exact: finite_bound.
- move=> _.
  have [g1 essential] := @menne_bounded_height_norms R Y nu g M measure_nu finite_nu g_meas M0 bounded g0.
  pose G := measure_essential_norm nu (fun y : R => `|y|%R) (total_scalar_function g).
  have G0 : (0 <= G)%E := @measure_essential_norm_nonnegative R Y R nu (fun y : R => `|y|%R) _.
  have G_finite : G \is a fin_num.
    rewrite (ge0_fin_numE G0); apply: le_lt_trans essential _; by rewrite ltey.
  have same : G = (fine G)%:E := esym (fineK G_finite).
  rewrite /= add0r /extended_positive_power.
  exact: (@menne2012_5_7_8_height_infinity_of_finite R X Y mu nu d g a delta beta (fine G)
    measure_mu measure_nu a0 delta0 beta0 d_meas g_meas g1 same finite_bound).
Qed.

End ComparisonHeightAllExponents.
