(** OpenAI (2026), Lemma 7.1. Quadratic order of the final comparison estimate *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPairPrice.
Variables (R : realType) (K D B X Y F : R).

(** Source for [aer_fit_pair_price]: blueprint eq:ce:overlap.
    The two applications of the linear estimate have
    the same constant. This expression collects the factors
    that remain after removing the square of the height. *)
Definition aer_fit_pair_price := K*(D*(Y+K*(D*(Y+F*(B*X)))*(B*X))).

(** Source for [aer_fit_pair_quadratic]: blueprint eq:ce:overlap.
    In the first estimate bound the square of the height
    by its first power. The second estimate multiplies
    this by the first order density error. *)
Theorem aer_fit_pair_quadratic a :
  0 <= K -> 0 <= D -> 0 <= B -> 0 <= X -> 0 <= Y -> 0 <= a <= 1 ->
  K*(D*(Y*a^+2+K*(D*(Y*a^+2+F*(B*(X*a))))*(B*(X*a)))) <=
    aer_fit_pair_price*a^+2.
Proof.
move=> kp dp bp xp yp /andP[ap low].
have bound : a^+2 <= a by rewrite expr2; apply: le_trans (ler_wpM2l ap low) _; rewrite mulr1.
have pos := mulr_ge0 bp (mulr_ge0 xp ap).
have first := ler_wpM2l yp bound.
have same : aer_fit_pair_price*a^+2 =
    K*(D*(Y*a^+2+K*(D*(Y*a+F*(B*(X*a))))*(B*(X*a)))) by rewrite /aer_fit_pair_price; ring.
rewrite same; apply: (ler_wpM2l kp); apply: (ler_wpM2l dp); rewrite lerD2l.
apply: (ler_wpM2r pos); apply: (ler_wpM2l kp); apply: (ler_wpM2l dp).
by rewrite lerD2r.
Qed.
End FitPairPrice.
