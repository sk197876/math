(** OpenAI (2026), Lemma 7.1. Derivative counts for the two interior estimates *)
From mathcomp Require Import all_boot all_order all_algebra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FitOrders.
Variables (m N : nat).
Local Notation Q := ((m+2)%:Z).
Local Notation s := (-Q).
Local Notation T := N%:Z.


(** Source for [aer_fit_gain_order]: blueprint eq:ce:inverse.
    The gain for the projected data ends one order below
    the graph. *)
Definition aer_fit_gain_order := ((m+2)+(N+2))%N.
Local Notation n := aer_fit_gain_order.

(** Source for [aer_fit_cutoff_order]: blueprint eq:ce:inverse.
    The second interior estimate needs one more derivative
    on each cutoff. *)
Definition aer_fit_cutoff_order := ((m+2)+n.+1+4)%N.
Local Notation d := aer_fit_cutoff_order.

(** Source for [aer_fit_orders]: blueprint eq:ce:inverse.
    An order of at least the dimension plus four suffices
    for the low frequency estimates. The graph order can
    be increased further to prescribe its jet. *)
Theorem aer_fit_orders :
  (m+4 <= N)%N ->
  [ /\ `|s|+2 <= T, s+n%:Z = T+2,
    `|s|+n.+1%:Z+4 = d%:Z, `|s|+n%:Z+4 <= d%:Z &
    `|s-1|+1 <= T /\ T+2 <= d%:Z ].
Proof.
move=> high.
have pos : 0 <= Q by [].
have abs : `|s| = Q by rewrite normrN (ger0_norm pos).
have bot : `|s|+2 <= T by rewrite abs -PoszD lez_nat -addnA.
have eqn : s+n%:Z = T+2 by rewrite /n (PoszD (m+2) (N+2)) addKr PoszD.
have aux : `|s|+n.+1%:Z+4 = d%:Z by rewrite abs -!PoszD.
have near : `|s|+n%:Z+4 <= d%:Z by rewrite -aux lerD2r lerD2l lez_nat.
split=> //; split.
- apply: le_trans (lerD (ler_normD _ _) (le_refl _)) _.
  rewrite [ `|-(1:int)|]normrN normr1 -addrA; exact bot.
rewrite -eqn; apply: le_trans _ near.
apply: le_trans _ (_ : `|s|+n%:Z <= `|s|+n%:Z+4); last by rewrite lerDl.
by rewrite lerD2r ler_norm.
Qed.
End FitOrders.
