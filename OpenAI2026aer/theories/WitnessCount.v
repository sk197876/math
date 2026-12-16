(** OpenAI (2026), Lemma 6.1. The number of useful intervals. *)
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

Section WitnessCount.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_room]: blueprint eq:pk:level-spacing.
    Keep the end intervals inside the traversal. *)
Lemma aer_witness_room (r B k : R) :
    16 <= r -> 16* r^+2 = B -> k <= 2* r ->
    B+2+k*(2* r) <= 2* B-2.
Proof.
move=> low eqn le.
have rn : 0 <= 2* r by lra.
by have := ler_wpM2r rn le; rewrite expr2 in eqn; nra.
Qed.

(** Source for [aer_witness_count]: blueprint pk:witnesses,
    eq:pk:level-spacing. If fewer than half the required
    intervals contribute, then the total loss exceeds
    the initial ratio and all the possible increases. *)
Lemma aer_witness_count (r B k n w : R) :
    16 <= r -> 16* r^+2 = B -> r <= k <= 2* r -> w <= 1 ->
    (k-n)*(128/B* r) <= w+k*(3/B) ->
    r/2 <= n.
Proof.
move=> low eqn /andP[lo hi] small budget.
have rp : 0 < r by lra.
have bp : 0 < B by rewrite -eqn; exact (mulr_gt0 (ltr0n R 16) (exprn_gt0 2 rp)).
have id1 : (k-n)*(128/B* r) = ((k-n)*(128* r))/B by ring.
have id2 : k*(3/B) = (k*3)/B by ring.
rewrite id1 id2 in budget.
have price := ler_wpM2r (ltW bp) budget.
rewrite [(w+_)* B]mulrDl !divfK ?gt_eqF // in price.
have cheap := ler_wpM2r (ltW bp) small.
rewrite leNgt; apply/negP=> few.
have lost : r/2 <= k-n by lra.
have cost := ler_wpM2r (ltW rp) lost.
have linear := ler_wpM2r (ltW rp) low.
by rewrite expr2 in eqn; nra.
Qed.
End WitnessCount.
