(** OpenAI (2026), Lemma 6.1. Uniform choice of the lower bound for the band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower
  RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessThreshold.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_threshold]: blueprint
    eq:pk:multi-witness and eq:pk:single-witness.
    Choose a single threshold for the two comparisons.
    The choice does not involve the bottom scale. *)
Theorem aer_witness_threshold (C c theta eps : R) :
    1 <= C -> 0 < c -> 0 < theta -> 0 < eps ->
    exists b : R, 4096 <= b /\ forall B, b <= B ->
      2050 <= c*(L B)^+2* theta /\ pow B (-eps) <= (10* C)^-1.
Proof.
move=> c1 cp tp ep.
pose x := 2050/(c* theta).
pose y := L (10* C)/eps.
pose b := Num.max 4096 (E (Num.max 1 (Num.max x y))).
have pc := mulr_gt0 cp tp.
have lp := mulr_gt0 (ltr0n R 10) (lt_le_trans ltr01 c1).
have first : 4096 <= b by rewrite /b le_max lexx.
exists b; split=> // B high.
have bp : 0 < B by exact (lt_le_trans (ltr0n R 4096) (le_trans first high)).
rewrite /b ge_max in high.
have le := (andP high).2.
rewrite -[B in _ <= B](real_exponential_logarithm laws bp) real_exponential_order
  !ge_max in le.
move/andP: le=> [l1 /andP[lo top]].
split.
- have step : L B <= (L B)^+2 by rewrite expr2; exact (ler_peMl (le_trans ler01 l1) l1).
  have cmp := le_trans lo step.
  rewrite /x ler_pdivrMr // in cmp.
  by move: cmp; rewrite mulrCA mulrA.
rewrite (real_power_positive_base _ bp)
  -[10* C](real_exponential_logarithm laws lp)
  -real_exponential_negative_inverse real_exponential_order.
rewrite /y ler_pdivrMr // in top.
by rewrite mulNr lerN2 [eps * _]mulrC.
Qed.
End WitnessThreshold.
