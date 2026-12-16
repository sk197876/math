(** Menne (2010), proof of Lemma 3.15(3), pp. 393–394.
    The balanced ball and the full-fibre mass lower bound give the
    cost of its fivefold enlargement in bad mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [menne_3_15_short_ball_cost]: Menne (2010), p. 394.
    The two volumes add to the ball volume, and the full-fibre
    volume is at most half the short-fibre volume. *)
Lemma menne_3_15_short_ball_cost (R : realType) (Q n : nat) (c v full short bad mass : R) :
  0 <= v -> v = full + short -> full <= short/2 -> 0 <= c ->
  (Q%:R - 1/2 <= c * (Q%:R - 1/4)) ->
  (Q%:R - 1/4)*v <= mass ->
  c*mass <= bad + Q%:R*full + (Q%:R-1)*short ->
  (5 : R)^+n*v <= (6*(5:R)^+n)*bad.
Proof.
move=> v0 partition full_short c0 comparison lower coarea.
have scaled_mass := ler_wpM2l c0 lower.
have scaled_volume := ler_wpM2r v0 comparison.
rewrite mulrA in scaled_mass.
have estimate := le_trans scaled_volume (le_trans scaled_mass coarea).
have sumE : bad + Q%:R*full + (Q%:R-1)*short =
    bad + (Q%:R-1/2)*v + full/2 - short/2.
  by rewrite partition; field; rewrite ?pnatr_eq0.
rewrite sumE in estimate.
have short_large : 2*v <= 3*short by lra.
have short_cost : short <= 4*bad by lra.
have ball_cost : v <= 6*bad by lra.
have -> : 6*(5:R)^+n*bad = (5:R)^+n*(6*bad) by ring.
have power0 : 0 <= (5:R)^+n by rewrite exprn_ge0 ?ler0n.
exact: (ler_wpM2l power0 ball_cost).
Qed.
