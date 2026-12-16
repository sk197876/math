(** OpenAI (2026), Section 5.3.
    Compare the dilation, the outer annulus and the
    transition of the cut-off with the same envelope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessTailBounds.
Variable R : realType.
Variables (s a b L D0 e delta tail f g : R).
Local Notation I := (s^+2*delta).
Local Notation A := ((D0+1)*(L+b+1)).
Hypotheses (bn : 0 <= b) (ln : 0 <= L) (dn : 0 <= D0)
  (en : 0 <= e) (e1 : e <= 1) (pn : 0 <= delta) (p1 : delta <= 1)
  (tn : 0 <= tail) (small : tail <= e*delta)
  (lo : f <= b*delta) (hi : g <= b*delta).

(** Source for [aer_excess_tail_bounds]: blueprint
    eq:ex:moment-derivative and eq:ex:rough-height.
    The two Gaussian averages are f and g. Their bounds
    are supplied by the envelope at s and at twice s. *)
Theorem aer_excess_tail_bounds E D G Y T :
    E <= (1+a^+2)*f+tail*g -> D <= f ->
    G <= tail*(L+g) -> Y <= D0*tail*g -> T <= D0*tail*(L+g) ->
    [ /\ 1 <= A, s^+2*E <= (2+a^+2)*(A*I), s^+2*D <= A*I,
      s^+2*G <= e*(A*I) & s^+2*Y <= e*(A*I) /\ s^+2*T <= e*(A*I) ].
Proof.
move=> se sd sg sy st.
have hl := addr_ge0 ln bn.
have hp := addr_ge0 hl ler01.
have hn := addr_ge0 dn ler01.
have ht : 1 <= L+b+1 by rewrite lerDr.
have hd : 1 <= D0+1 by rewrite lerDr.
have hd0 : D0 <= D0+1 by rewrite lerDl ler01.
have hc : L+b <= L+b+1 by rewrite lerDl ler01.
have b1 : 1 <= A.
  exact (le_trans ht (ler_peMl hp hd)).
have ab : b <= A.
  apply: (le_trans _ (ler_peMl hp hd)); apply: (le_trans _ hc).
  by rewrite lerDr.
have l2 := le_trans hi (ler_piMr bn p1).
have ag : L+g <= L+b+1.
  exact (le_trans (lerD (lexx L) l2) hc).
have h1 : D0*(L+g) <= A.
  exact (le_trans (ler_wpM2l dn ag) (ler_wpM2r hp hd0)).
have h2 : L+g <= A.
  exact (le_trans ag (ler_peMl hp hd)).
have fs := le_trans lo (ler_wpM2r pn ab).
have gs := le_trans hi (ler_wpM2r pn ab).
have t1 := le_trans small (le_trans (ler_piMl pn e1) p1).
have An := le_trans ler01 b1.
have eqn : s^+2*(A*delta) = A*I by ring.
have edge v (av : v <= A) : s^+2*(tail*v) <= e*(A*I).
  apply: (le_trans (ler_wpM2l (sqr_ge0 s)
    (le_trans (ler_wpM2l tn av) (ler_wpM2r An small)))).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have size : s^+2*(D0*tail*(L+g)) <= e*(A*I).
  by rewrite [D0*tail*(L+g)]mulrAC [D0*(L+g)*tail]mulrC; exact (edge _ h1).
split; first exact b1.
- apply: (le_trans (ler_wpM2l (sqr_ge0 s) se)).
  have main := ler_wpM2l (addr_ge0 ler01 (sqr_ge0 a)) fs.
  have far := le_trans (ler_wpM2l tn gs) (ler_piMl (mulr_ge0 An pn) t1).
  apply: (le_trans (ler_wpM2l (sqr_ge0 s) (lerD main far))).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
- rewrite -eqn; exact (ler_wpM2l (sqr_ge0 s) (le_trans sd fs)).
- exact (le_trans (ler_wpM2l (sqr_ge0 s) sg) (edge _ h2)).
split; last exact (le_trans (ler_wpM2l (sqr_ge0 s) st) size).
apply: (le_trans _ size); apply: (ler_wpM2l (sqr_ge0 s)); apply: (le_trans sy).
by apply: (ler_wpM2l (mulr_ge0 dn tn)); rewrite lerDr.
Qed.
End ExcessTailBounds.
