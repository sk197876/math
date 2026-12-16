(** OpenAI (2026), Lemma 6.1. Width and number of the intervals. *)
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

Section WitnessSize.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_number]: blueprint eq:pk:level-spacing.
    Choose the least integer at least the interval width. *)
Lemma aer_witness_number (r : R) :
    1 <= r -> exists k : nat, r <= k%:R <= 2* r.
Proof.
move=> r1.
pose P n := r <= n%:R.
have ex : exists n, P n.
  exists (Num.Def.archi_bound r); exact (ltW (archi_boundP (le_trans ler01 r1))).
have [n hit least] := @ex_minnP P ex.
exists n; apply/andP; split=> //.
case: n hit least=> [|n] hit least; first by lra.
have step : n%:R < r.
  rewrite ltNge; apply/negP=> bad.
  by have := least n bad; rewrite ltnn.
by rewrite -addn1 natrD; lra.
Qed.

(** Source for [aer_witness_roots]: blueprint eq:pk:level-spacing.
    The intervals can have width one quarter of the square
    root. This is at least the prescribed separation. *)
Lemma aer_witness_roots (B : R) :
    4096 <= B ->
    let r := pow B (1/2)/4 in
    [ /\ 16 <= r, 16* r^+2 = B & pow B (1/3) <= r ].
Proof.
move=> size r.
have bp : 0 < B by lra.
have rp : 0 < r by apply: divr_gt0; [exact (real_power_strictly_positive _ bp)|by rewrite ltr0n].
have sq : (pow B (1/2))^+2 = B.
  rewrite (real_power_positive_base _ bp) -real_exponential_natural_multiple.
  have id : 2*(1/2* L B) = L B by field.
  by rewrite id (real_exponential_logarithm laws bp).
have eqn : 16* r^+2 = B.
  rewrite /r; apply: eq_trans _ sq.
  by rewrite !expr2; field.
have lo : 16 <= r.
  rewrite leNgt; apply/negP=> small.
  by have := lt_le_trans (ltac:(by rewrite (ltr_pM2r rp)) : r* r < 16* r)
    (ler_wpM2l (ler0n R 16) (ltW small)); rewrite expr2 in eqn; lra.
split=> //.
have pp : 0 < pow B (1/3) by exact (real_power_strictly_positive _ bp).
have cube : (pow B (1/3))^+3 = B.
  rewrite (real_power_positive_base _ bp) -real_exponential_natural_multiple.
  have id : 3*(1/3* L B) = L B by field.
  by rewrite id (real_exponential_logarithm laws bp).
rewrite -(@ler_pXn2r _ 3) ?nnegrE //; try exact (ltW pp); try exact (ltW rp).
by rewrite cube -eqn [r^+3]exprS; exact (ler_wpM2r (sqr_ge0 r) lo).
Qed.
End WitnessSize.
