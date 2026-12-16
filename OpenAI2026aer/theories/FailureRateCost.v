(** OpenAI (2026), Lemma 7.2. Normalisation at the two endpoint radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureRateCost.
Variable R : realType.

Variable m : nat.
Variables (a ell r : R).
Hypotheses (ap : 0 < a) (ep : 0 < ell) (rr : a* ell <= r <= ell).

(** Source for [aer_failure_rate_cost]: blueprint eq:ce:limitfrequency.
    The ratio of the two radii pays for the change in the
    normalising volume. *)
Lemma aer_failure_rate_cost (x c : R) :
    0 <= c -> `|x| <= r^+2*(c* ell^+m) ->
    `|x/r^+m| <= c* ell^+2/a^+m.
Proof.
move=> cn cap.
have ae := mulr_gt0 ap ep.
have rp := lt_le_trans ae (andP rr).1.
have ac := exprn_gt0 m ap.
have rn := exprn_gt0 m rp.
have nv : 0 <= (r^+m)^-1 by rewrite invr_ge0; exact: ltW.
rewrite normrM (ger0_norm nv) ler_pdivrMr //.
have pow := lerXn2r m (ltW ae) (ltW rp) (andP rr).1.
have sq := lerXn2r 2 (ltW rp) (ltW ep) (andP rr).2.
have cn1 := mulr_ge0 cn (ltW (exprn_gt0 m ep)).
have nn := divr_ge0 (mulr_ge0 cn (sqr_ge0 ell)) (ltW ac).
apply: (le_trans (le_trans cap (ler_wpM2r cn1 sq))).
apply: le_trans _ (ler_wpM2l nn pow).
by rewrite exprMn [leRHS]mulrA divfK ?gt_eqF // [c* ell^+2]mulrC mulrA.
Qed.

(** Source for [aer_failure_rate_outer]: blueprint eq:ce:limitfrequency.
    Use the bound from the whole fitting disk at the
    larger radius. *)
Lemma aer_failure_rate_outer x A b U :
    0 <= A -> A/a^+m <= U ->
    `|x| <= r^+2*(A* b^+2* ell^+m) ->
    x/r^+m <= U*(b^+2* ell^+2).
Proof.
move=> an fee bound.
have cost := aer_failure_rate_cost (mulr_ge0 an (sqr_ge0 b)) bound.
apply: (le_trans (le_trans (ler_norm _) cost)).
rewrite -[A* b^+2* ell^+2]mulrA mulrAC.
exact (ler_wpM2r (mulr_ge0 (sqr_ge0 b) (sqr_ge0 ell)) fee).
Qed.

(** Source for [aer_failure_rate_inner]: blueprint eq:ce:limitfrequency.
    At the smaller radius the local height replaces
    the uniform bound. *)
Lemma aer_failure_rate_inner x B Y U :
    0 <= B -> 0 <= Y -> B/a^+m <= U ->
    `|x| <= r^+2*(B*(Y/ell^+2)* ell^+m) ->
    -(x/r^+m) <= U* Y.
Proof.
move=> bn yn fee bound.
have cn := mulr_ge0 bn (divr_ge0 yn (sqr_ge0 ell)).
have cost := aer_failure_rate_cost cn bound.
have low : -(x/r^+m) <= `|x/r^+m| by rewrite -[leRHS]normrN ler_norm.
apply: (le_trans (le_trans low cost)).
rewrite -[B*_* ell^+2]mulrA divfK ?gt_eqF ?exprn_gt0 // mulrAC.
exact (ler_wpM2r yn fee).
Qed.
End FailureRateCost.
