(** OpenAI (2026), Proposition 4.3. The derivative of the scaled
    signed mass on the comparison interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus NearHitVertical.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitErrors.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

Variables (M : R -> R) (s P z U V e b C J H : R).
Local Notation A := (fun r : R => r^+2*M r).

(** Source for [aer_near_hit_errors]: blueprint
    eq:ct:nearhit-bank and eq:lt:gaussian-curved. The
    radial integral has the favourable sign. *)
Theorem aer_near_hit_errors :
  0 < s -> 0 <= z ->
  D A s ((s^+2*(2*M s-P) + s^+2*z + e + b)/s) ->
  `|e| <= s^+2*C*U -> `|b| <= s^+2*J*V -> C*U+J*V <= H ->
  exists a, D A s a /\ s*(2*M s-P-H) <= a.
Proof.
move=> sp zn der bulk edge paid.
eexists; split; first exact der.
have r0 := mulr_ge0 (sqr_ge0 s) zn.
have hi := ler_norm (-e); have lo := ler_norm (-b).
rewrite normrN in hi; rewrite normrN in lo.
have le := lerD (le_trans hi bulk) (le_trans lo edge).
rewrite -[s^+2*C*U]mulrA -[s^+2*J*V]mulrA -mulrDr in le.
have high := le_trans le (ler_wpM2l (sqr_ge0 s) paid).
rewrite ler_pdivlMr // mulrAC -expr2 mulrBr.
by lra.
Qed.
End NearHitErrors.
