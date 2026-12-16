(** OpenAI (2026), Lemma 7.1. Absorption of the error terms in the displacement tests *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FitRowEstimate.
Variables (R : realType) (l : nat).
Variables (e chi a K L : R).
Variables (d y f g : 'I_l -> R).
Local Notation row r := (chi^+2*(y r)^+2+d r*f r-chi^+2*d r*g r).
Local Notation T := (l%:R : R).
Hypotheses (cp : 0 <= chi) (ca : chi <= 1)
  (ap : 0 <= a) (kp : 0 <= K) (ep : 0 <= e) (lp : 0 <= L)
  (height : forall r, `|d r| <= a)
  (cutoff : forall r, `|f r| <= 2*chi*K*y r)
  (trace : forall r, `|g r| <= L*e).


(** Source for [aer_fit_row_estimate]: blueprint eq:ce:moment.
    Absorb the derivative of the cutoff into half of the energy
    of this row. *)
Lemma aer_fit_row_estimate r :
  chi^+2*(y r)^+2 <= 2*row r + 4*(a*K)^+2 + 2*chi^+2*a*L*e.
Proof.
have cross : -(d r*f r) <= a*(2*chi*K*y r).
  apply: le_trans (ler_norm _) _; rewrite normrN normrM.
  exact (ler_pM (normr_ge0 _) (normr_ge0 _) (height r) (cutoff r)).
have err : d r*g r <= a*(L*e).
  apply: le_trans (ler_norm _) _; rewrite normrM.
  exact (ler_pM (normr_ge0 _) (normr_ge0 _) (height r) (trace r)).
have eqn : 2*row r + 4*(a*K)^+2 + 2*chi^+2*a*L*e - chi^+2*(y r)^+2 =
    (chi*y r-2*(a*K))^+2 + 2*(a*(2*chi*K*y r)- -(d r*f r)) +
    2*chi^+2*(a*(L*e)-d r*g r) by ring.
by rewrite -subr_ge0 eqn !addr_ge0 ?sqr_ge0 ?mulr_ge0 ?ler0n ?subr_ge0.
Qed.

(** Source for [aer_fit_energy_price]: blueprint eq:ce:moment.
    The price depends on the number of vertical rows and fixed
    test and Hessian bounds. *)
Definition aer_fit_energy_price := 4*T*4*K^+2+(4*T*L)^+2.
Local Notation cost := aer_fit_energy_price.

(** Source for [aer_fit_energy_absorb]: blueprint eq:ce:moment.
    The minimal graph equation makes the remaining Hessian
    term proportional to the gap. After summation this term
    can be absorbed as well. *)
Theorem aer_fit_energy_absorb :
  e^+2 <= 2*(\sum_(r<l) (y r)^+2) ->
  chi^+2*e^+2 <= 8*(\sum_(r<l) row r)+cost*a^+2.
Proof.
move=> tilt.
have rows : (\sum_(r<l) chi^+2*(y r)^+2) <=
    \sum_(r<l) (2*row r + 4*(a*K)^+2 + 2*chi^+2*a*L*e)
  by apply: ler_sum=> r _; exact (aer_fit_row_estimate r).
have count (x : R) : (\sum_(r<l) x) = T*x by rewrite sumr_const card_ord mulr_natl.
rewrite -mulr_sumr big_split /= big_split /= -mulr_sumr count count in rows.
have cut : chi^+2 <= 1 by have := lerXn2r 2 cp ler01 ca; rewrite expr1n.
pose Y := \sum_(r<l) (y r)^+2.
pose X := \sum_(r<l) row r.
have eqn : 8*X+cost*a^+2-chi^+2*e^+2 =
    4*(2*X+T*(4*(a*K)^+2)+T*(2*chi^+2*a*L*e)-chi^+2*Y) +
    2*chi^+2*(2*Y-e^+2) + (chi*e-4*T*chi*a*L)^+2 +
    (1-chi^+2)*(4*T*a*L)^+2 by rewrite /cost; ring.
rewrite -subr_ge0 eqn.
apply: addr_ge0; last by rewrite mulr_ge0 ?subr_ge0 ?sqr_ge0.
apply: addr_ge0; last exact: sqr_ge0.
apply: addr_ge0; first by rewrite mulr_ge0 ?ler0n ?subr_ge0.
by rewrite mulr_ge0 ?mulr_ge0 ?ler0n ?sqr_ge0 ?subr_ge0.
Qed.
End FitRowEstimate.
