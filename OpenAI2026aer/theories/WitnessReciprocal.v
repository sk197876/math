(** OpenAI (2026), Lemma 6.1. The comparison function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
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

Section WitnessReciprocal.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_constant]: blueprint pk:witnesses,
    differentiation of the constant term. *)
Lemma aer_witness_constant (c x : R) : diff (fun _ => c) x 0.
Proof.
move=> e ep; exists 1; split; first exact: ltr01.
by move=> h _; rewrite subrr mul0r subrr normr0.
Qed.

(** Source for [aer_witness_error]: blueprint eq:pk:weighted-scalar.
    Majorise the power error by the derivative of
    the comparison function. *)
Lemma aer_witness_error (P : nat) (x : R) :
    (2 <= P)%N -> 1 <= x -> (x^+P)^-1 <= (x^-1)^+2.
Proof.
move=> hp x1.
have xp := lt_le_trans ltr01 x1.
by rewrite exprVn (lef_pV2 (exprn_gt0 P xp) (exprn_gt0 2 xp)); exact (ler_weXn2l x1 hp).
Qed.

(** Source for [aer_witness_reciprocal]: blueprint pk:witnesses
    and eq:pk:time-identity. The derivative of the comparison
    function is small compared with its value for x at least 8. *)
Lemma aer_witness_reciprocal (x : R) :
    8 <= x ->
    let F := fun y : R => 1/2-y^-1 in
    let p := (x^-1)^+2 in
    [ /\ diff F x p, 0 <= F x-p <= 1, p <= F x &
        forall y, x <= y -> F y-F x <= F x*(y-x) ].
Proof.
move=> low F p.
have xp : 0 < x by lra.
have sm : x^-1 <= 1/8 by rewrite mul1r (lef_pV2 xp (ltr0n R 8)).
have xn : 0 <= x^-1 by rewrite invr_ge0; exact (ltW xp).
have pn : 0 <= p by exact (sqr_ge0 _).
have tiny : p <= F x by rewrite /p /F expr2; nra.
split=> //.
- have d := has_real_curve_derivative_subtract (aer_witness_constant (1/2) x)
    (real_curve_reciprocal_actual_derivative (lt0r_neq0 xp)).
  by rewrite sub0r opprK in d.
- apply/andP; split; first by rewrite subr_ge0.
  by rewrite /F; lra.
move=> y le.
have yp := lt_le_trans xp le.
have ys : y^-1 <= x^-1 by rewrite (lef_pV2 yp xp).
have bound := le_trans (ler_wpM2l xn ys) (ltac:(by rewrite -expr2; exact tiny) : (x^-1)*(x^-1) <= F x).
have price := ler_wpM2r (ltac:(by rewrite subr_ge0) : 0 <= y-x) bound.
apply: le_trans price.
have id : (x^-1* y^-1)*(y-x) = x^-1-y^-1.
  by rewrite mulrBr -mulrA mulVf ?gt_eqF // mulr1 mulrAC mulVf ?gt_eqF // mul1r.
by rewrite id /F; lra.
Qed.
End WitnessReciprocal.
