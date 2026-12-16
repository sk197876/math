(** OpenAI (2026), Lemma 7.1. Changes of scale in the two first moment estimates *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPairAllowance.
Variables (R : realType) (m j : nat) (B H : R).


(** Source for [aer_fit_pair_allowance]: blueprint eq:ce:overlap.
    The first moment scales by one extra power of the
    radius. The relative heights of two consecutive
    scales differ by a fixed factor. *)
Definition aer_fit_pair_allowance :=
  B*(2^+m.+1*(H*(2^+j.-1)^+2)+H).

(** Source for [aer_fit_pair_allowance_ge0]: blueprint eq:ce:overlap. *)
Lemma aer_fit_pair_allowance_ge0 : 0 <= B -> 0 <= H -> 0 <= aer_fit_pair_allowance.
Proof.
move=> bp hp.
by rewrite /aer_fit_pair_allowance mulr_ge0 // addr_ge0 // mulr_ge0 ?mulr_ge0 ?exprn_ge0.
Qed.

Variables (M s r t d : R).
Local Notation h a := (M*(a/s)^+j.-1).
Hypotheses (bp : 0 <= B) (hp : 0 <= H) (ratio : r = d*t)
  (cases : d = 1 \/ d = 2).

(** Source for [aer_fit_pair_allowance_bound]: blueprint eq:ce:overlap.
    The same estimate applies when the radii agree. *)
Lemma aer_fit_pair_allowance_bound :
  B*(d^+m.+1*(H*(h r)^+2)+H*(h t)^+2) <= aer_fit_pair_allowance*(h t)^+2.
Proof.
have pos : 0 <= d by case: cases=> -> //.
have le : d <= 2 by case: cases=> ->; lra.
have power n := lerXn2r n pos (ler0n R 2) le.
have factor : h r = d^+j.-1*h t.
  by rewrite ratio -mulrA (exprMn j.-1 d) mulrCA.
have eqn : d^+m.+1*(H*(h r)^+2)+H*(h t)^+2 =
    (d^+m.+1*(H*(d^+j.-1)^+2)+H)*(h t)^+2 by rewrite factor; ring.
rewrite /aer_fit_pair_allowance eqn mulrA.
apply: (ler_wpM2r (sqr_ge0 _)); apply: (ler_wpM2l bp).
rewrite lerD2r.
apply: ler_pM; first exact (exprn_ge0 _ pos).
- exact (mulr_ge0 hp (sqr_ge0 _)).
- exact (power _).
apply: (ler_wpM2l hp).
exact (lerXn2r 2 (exprn_ge0 _ pos) (exprn_ge0 _ (ler0n R 2)) (power _)).
Qed.
End FitPairAllowance.
