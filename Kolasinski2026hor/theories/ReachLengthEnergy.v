(** MK2, Corollary 3.17. Schwarz's inequality on the
    parameter interval bounds the square of a path's length
    by its energy. A constant-speed minimiser attains the
    bound since the chosen parameter interval has length one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionBasic
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  SummableRealFunctionUP RadialHolderExtensionPolar SobolevSquareIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachLengthEnergy.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hmu : is_measure mu.
Hypothesis hMass : mu setT = 1%E.
Local Notation Integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_path_schwarz (speed : T -> R) L E :
  (forall t, 0 <= speed t) ->
  is_measure_measurable_function mu
    (partial_function_total (speed : T -> real_norm_metric_space (scalar_absolute_value_norm R))) ->
  Integral speed L -> Integral (fun t=> (speed t)^+2) E ->
  0 <= L /\ L^+2 <= E.
Proof.
move=> hNonneg hMeas hL hE.
have hE0 := total_integral_nonnegative hmu (fun t => exprn_ge0 2 (hNonneg t)) hE.
rewrite lee_fin in hE0.
have [J [hJ /andP [hJ0 hBound]]] := @sobolev_finite_measure_schwarz R T mu hmu
  1 E speed hMass hE0 hNonneg hMeas hE.
have hEq := EFin_inj (measure_integral_unique hJ hL).
rewrite hEq sqrtr1 mul1r in hJ0 hBound.
split; first exact hJ0.
by rewrite -(sqr_sqrtr hE0) ler_pXn2r ?nnegrE ?sqrtr_ge0.
Qed.

Lemma mk2_length_minimum_implies_energy_minimum (speed : T -> R) d L E :
  0 <= d -> d <= L ->
  (forall t, 0 <= speed t) ->
  is_measure_measurable_function mu
    (partial_function_total (speed : T -> real_norm_metric_space (scalar_absolute_value_norm R))) ->
  Integral speed L -> Integral (fun t=> (speed t)^+2) E ->
  d^+2 <= E.
Proof.
move=> hd hMin hs hMeas hL hE.
have [hL0 hLE] := mk2_path_schwarz hs hMeas hL hE.
apply: le_trans _ hLE.
by rewrite ler_pXn2r ?nnegrE.
Qed.
End ReachLengthEnergy.
