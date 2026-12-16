(** OpenAI (2026), Lemma 6.1. The error over a single band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison WitnessReciprocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessLinear.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_linear]: blueprint pk:witnesses,
    eq:pk:source-transition. Use a linear comparison on a
    single band. Its variation depends on the width of
    the band alone. *)
Lemma aer_witness_linear (w B x : R) (P : nat) :
    (2 <= P)%N -> 16 <= B -> B <= x <= 2* B -> 0 <= w <= 1/2 ->
    let e := (B^-1)^+2 in
    let F := fun y : R => w+e*(y+2) in
    [ /\ diff F x e, (x^+P)^-1 <= e,
      0 <= F x-e <= 1, w <= F x <= w+3/B &
      forall y, x <= y -> F y-F x <= F x*(y-x) ].
Proof.
move=> power size /andP[lo hi] /andP[wn top] e F.
have bp : 0 < B by lra.
have xp := lt_le_trans bp lo.
have bn : 0 <= B^-1 by rewrite invr_ge0; exact (ltW bp).
have xn : 0 <= x^-1 by rewrite invr_ge0; exact (ltW xp).
have vs : B^-1 <= 1/16 by rewrite mul1r (lef_pV2 bp (ltr0n R 16)).
have en : 0 <= e by exact (sqr_ge0 _).
have ek : e* B = B^-1 by rewrite /e expr2 -mulrA mulVf ?gt_eqF // mulr1.
have two := le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 16) size.
have arith := lerD hi two.
rewrite (_ : 2* B+B = 3* B) in arith; last by ring.
have price := ler_wpM2l en arith.
rewrite mulrCA ek in price.
have small : e <= e*(x+2) by apply: ler_peMr en _; lra.
have low : 0 <= F x-e by rewrite /F; lra.
have bound : F x <= w+3/B by rewrite /F; lra.
split.
- have eqn : F = (fun y => (w+2* e)-(-e)* y) by apply: funext=> y; rewrite /F; ring.
  have der := has_real_curve_derivative_subtract
    (aer_witness_constant (w+2* e) x) (scalar_slope_actual_derivative (-e) x).
  by rewrite eqn; rewrite sub0r opprK in der.
- apply: le_trans (aer_witness_error power (ltac:(by lra) : 1 <= x)) _.
  by apply: (lerXn2r 2 xn bn); rewrite (lef_pV2 xp bp).
- by apply/andP; split=> //; lra.
- by apply/andP; split=> //; rewrite /F; lra.
move=> y le.
have eqn : F y-F x = e*(y-x) by rewrite /F; ring.
rewrite eqn; apply: ler_wpM2r; first by rewrite subr_ge0.
by rewrite subr_ge0 in low.
Qed.
End WitnessLinear.
