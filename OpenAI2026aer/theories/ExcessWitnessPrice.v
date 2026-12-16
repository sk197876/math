(** OpenAI (2026), Section 5.3 and Lemma 6.2.
    Normalisation of a witness of vertical flux. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessWitnessPrice.
Variable R : realType.
Variables (s delta L U I D H F r : R).

(** Source for [aer_excess_witness_price]: blueprint eq:pk:flux-lower.
    A single well has H equal to zero. A fixed small
    fraction of the tilt suffices in the other case. *)
Theorem aer_excess_witness_price :
    0 < s -> I = s^+2*delta ->
    U <= L^+2*I -> 3*(I/L) <= D -> 10*H <= D ->
    r <= I/L -> 2*D <= 2*s^+2*F+(10*H+r) ->
    U <= s^+2*(L^+2*delta) /\ delta/L <= F.
Proof.
move=> sp id0 high low edge small step.
split.
- by rewrite id0 mulrCA in high.
rewrite -(ler_pM2l (exprn_gt0 2 sp)) mulrA -id0.
by rewrite -[2*s^+2*F]mulrA in step; lra.
Qed.

(** Source for [aer_excess_witness_moment]: blueprint
    eq:pk:flux-moments. The price L can be chosen larger
    than the inverse of the moment coefficient. *)
Lemma aer_excess_witness_moment (w : R) :
    0 <= U -> 1 <= L -> L^-1 <= w -> w*U <= I ->
    U <= L^+2*I.
Proof.
move=> un l1 price high.
have lp := lt_le_trans ltr01 l1.
have low := le_trans (ler_wpM2r un price) high.
have ip := le_trans (mulr_ge0 (ltac:(by rewrite invr_ge0 ltW) : 0 <= L^-1) un) low.
rewrite mulrC ler_pdivrMr // in low.
rewrite expr2 -mulrA.
apply: (le_trans _ (ler_peMl (mulr_ge0 (ltW lp) ip) l1)).
by rewrite mulrC.
Qed.
End ExcessWitnessPrice.
