(** OpenAI (2026), Lemma 8.1.
    Contribution of the reference measure to the collar estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CollarAbsorption.
Variables (R : realType) (E H G r d g C : R).
Local Notation Y := (E+r^+2*H).
Local Notation X := (g*(E+H)+r^+2*H).
Hypotheses (ep : 0 <= E) (hp : 0 <= H) (cp : 0 <= C)
  (r1 : r^+2 <= 1) (g0 : 0 <= g) (g1 : g <= 1) (dg : d^+2 <= g)
  (weight : G <= C*r^+2*(H+d^+2*E)).

(** Source for [aer_collar_reference]: blueprint in:collar,
    after eq:in:bulksigned. In the signed estimate the coefficient
    of the tilt energy in the reference term is at most Cg. *)
Lemma aer_collar_reference :
  G <= C*Y /\ G <= C*X.
Proof.
have le : r^+2*(d^+2*E) <= g*E.
  exact (le_trans (ler_piMl (mulr_ge0 (sqr_ge0 d) ep) r1)
    (ler_wpM2r ep dg)).
have bound := weight; rewrite -mulrA mulrDr (addrC (r^+2 * H)) in bound.
split.
- apply: (le_trans bound); apply: (ler_wpM2l cp).
  exact (lerD (le_trans le (ler_piMl ep g1)) (lexx _)).
apply: (le_trans bound); apply: (ler_wpM2l cp).
exact (lerD (le_trans le (ler_wpM2l g0 (ler_wpDr hp (lexx _)))) (lexx _)).
Qed.

(** Source for [aer_collar_bulk_remainder]: blueprint in:collar,
    eq:in:bulksigned. Only the remainder is estimated, so that
    the leading coefficient of E remains one. *)
Theorem aer_collar_bulk_remainder :
  C*G + g*(C*(E+G)+C*H) <= C*(C+(1+C))*X.
Proof.
have [_ upper] := aer_collar_reference.
have x0 : 0 <= X := addr_ge0 (mulr_ge0 g0 (addr_ge0 ep hp)) (mulr_ge0 (sqr_ge0 r) hp).
have le : g*G <= C*X :=
  le_trans (ler_wpM2l g0 upper) (ler_piMl (mulr_ge0 cp x0) g1).
rewrite (mulrDr C C (1+C)) (mulrDl (C*C)) -[C*C*_]mulrA -[C*(1+C)*_]mulrA.
apply: (lerD (ler_wpM2l cp upper)).
have same : g*(C*(E+G)+C*H) = C*(g*(E+H)+g*G) by ring.
rewrite same mulrDl mul1r.
apply: (ler_wpM2l cp).
exact (lerD (ler_wpDr (mulr_ge0 (sqr_ge0 r) hp) (lexx _)) le).
Qed.

End CollarAbsorption.
