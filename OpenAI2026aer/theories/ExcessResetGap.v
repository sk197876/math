(** OpenAI (2026), Proposition 5.4. The positive terms at a reset. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessResetGap.
Variable R : realType.
Variables (I Z w u p h q d : R).
Local Notation r := (1+w*h).
Local Notation c := (4*r-2).

(** Source for [aer_excess_reset_slopes]: blueprint
    eq:ex:barrier-derivative and eq:ex:reset-algebra.
    The number h here is the coefficient denoted by h_1
    in the calculation divided by the moment coefficient. *)
Lemma aer_excess_reset_slopes :
    0 < I -> 0 <= Z <= I -> 0 <= w <= 1 ->
    0 <= q <= 1/8 -> 0 <= d <= 1/8 -> h*I = d*Z-q*I ->
    -1/8 <= h <= 1/8 /\ 7/8 <= r <= 9/8.
Proof.
move=> ip /andP[zn zi] /andP[wn w1] /andP[qn q1] /andP[dn d1] id0.
have pn := ltW ip.
have qn0 := mulr_ge0 qn pn.
have dn0 := mulr_ge0 dn zn.
have qh := ler_wpM2r pn q1.
have dh := ler_pM dn zn d1 zi.
have low : -1/8 <= h by rewrite -(ler_pM2r ip); lra.
have high : h <= 1/8 by rewrite -(ler_pM2r ip); lra.
have left := ler_wpM2l wn low.
have right := ler_wpM2l wn high.
by rewrite [w*(-1/8)]mulrC in left; rewrite [w*(1/8)]mulrC in right;
  split; apply/andP; split; lra.
Qed.

(** Source for [aer_excess_reset_gap]: blueprint
    eq:ex:reset-algebra. The terms in I and Z pay
    separately for the errors with one and several wells. *)
Theorem aer_excess_reset_gap :
    0 <= I -> 0 <= Z -> 0 <= w <= 1/8 -> 7/8 <= r ->
    1/2 <= 1+w* p -> 0 <= q -> 0 <= d <= 1/8 ->
    h*I = d*Z-q*I ->
    q*I+Z <= (4*w-2)*h*I+4*r*(1+w* p)*Z.
Proof.
move=> ip zn /andP[wn w1] rl al qn /andP[dn d1] id0.
have hh : 1 <= 2-4*w by lra.
have hn := le_trans ler01 hh.
have hl : 2-4*w <= 2 by lra.
have low := ler_peMl (mulr_ge0 qn ip) hh.
have loss := ler_pM hn dn hl d1.
have neg := ler_wpM2r zn loss.
have big : 3/2 <= 4*r*(1+w* p).
  have first : 3 <= 4*r by lra.
  have le := ler_pM (ler0n R 3) (ltac:(by rewrite divr_ge0) : (0:R) <= 1/2) first al.
  by apply: (le_trans _ le); lra.
have pos := ler_wpM2r zn big.
rewrite -[(4*w-2)*h*I]mulrA id0.
have eqn : (4*w-2)*(d*Z-q*I) = (2-4*w)*(q*I)-(2-4*w)*d*Z by ring.
by rewrite eqn; lra.
Qed.
End ExcessResetGap.
