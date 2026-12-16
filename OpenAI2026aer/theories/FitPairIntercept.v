(** OpenAI (2026), Lemma 7.1. Choice of a common vertical origin on neighbouring cells *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom.
From OpenAI2026aer Require Import FitRingSquare.
From OpenAI2026aer Require Import FitCellScale FitDyadicAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPairIntercept.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Variables (x y : E) (r t : R).
Hypotheses (tp : 0 < t) (lo : t <= r) (hi : r <= 2*t) (near : N (x-y) <= r).
Variable l : nat.
Local Notation Y := (R_n R l).
Local Notation ip := (@euclidean_inner_productP R l).
Local Notation size := (inner_norm ip).
Variables (f g : E -> Y) (A B D : R) (z : E) (w : Y).
Hypotheses (ap : 0 <= A) (bp : 0 <= B) (large : 1 <= D)
  (lip1 : size (f x-f z) <= A*N (x-z))
  (lip2 : size (g y-g z) <= A*N (y-z))
  (center : N (z-y) <= t)
  (height1 : size (w-f z) <= B*r) (height2 : size (w-g z) <= B*t).


(** Source for [aer_fit_pair_intercept]: blueprint eq:ce:overlap.
    Compare the intercepts at a common point of the
    support above the smaller ball. This preliminary
    estimate has only first order in the height. *)
Theorem aer_fit_pair_intercept :
  size ((D*t)^-1 *: (f x-g y)) <= 5*A+3*B.
Proof.
have pos := mulr_gt0 (lt_le_trans ltr01 large) tp.
have ip0 : 0 <= (D*t)^-1 by rewrite invr_ge0 ltW.
rewrite inner_normZ (ger0_norm ip0) mulrC ler_pdivrMr //.
have px : N (x-z) <= 4*t.
  have tri := inner_norm_triangle (@euclidean_inner_productP R m) (x-y) (y-z).
  rewrite addrA subrK -[y-z]opprB inner_normN in tri.
  have cap := le_trans tri (lerD (le_trans near hi) center).
  apply: le_trans cap _; by rewrite -[t in _+t]mul1r -mulrDl ler_pM2r // natr1 ler_nat.
have py : N (y-z) <= t by rewrite -[y-z]opprB inner_normN.
have ff := le_trans lip1 (ler_wpM2l ap px).
have gg := le_trans lip2 (ler_wpM2l ap py).
have hh := le_trans height1 (ler_wpM2l bp hi).
have tri (a b c : Y) : size (a-c) <= size (a-b)+size (c-b).
  by have := inner_norm_triangle ip (a-b) (b-c); rewrite addrA subrK -[b-c]opprB inner_normN.
have first := le_trans (tri (f x) (f z) w) (lerD ff hh).
have second := le_trans (tri (g y) (g z) w) (lerD gg height2).
have bound := le_trans (tri (f x) w (g y)) (lerD first second).
have eqn : A*(4*t)+B*(2*t)+(A*t+B*t) = (5*A+3*B)*t by ring.
rewrite eqn in bound.
have coef := addr_ge0 (mulr_ge0 (ler0n R 5) ap) (mulr_ge0 (ler0n R 3) bp).
apply: le_trans bound _; apply: (ler_wpM2l coef).
by rewrite -[leLHS]mul1r ler_pM2r.
Qed.
End FitPairIntercept.
