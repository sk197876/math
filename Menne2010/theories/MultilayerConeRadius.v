(** Menne (2010), proof of Lemma 3.12(1), pp. 386–388.
    The coefficient in the lower bound for the mass of an
    additional plane is strictly decreasing with its
    normalised height. The defining equation of lambda
    excludes every additional plane of height less than lambda t. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra.
From Federer Require Import RealPower.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MultilayerConeRadius.
Variables (R : realType) (n : nat) (delta2 s0 : R).
Local Notation p := (n%:R/2).
Local Notation c := (real_power (s0^+2/(1-s0^+2)) p).
Local Notation F t := (real_power (1-t^+2) p - c*t^+n).

Lemma menne_3_12_layer_volume_strict_decrease (u w : R) :
  (0 < n)%N -> 0 <= u -> u < w -> w <= 1 ->
  F w < F u.
Proof.
move=> n0 u0 uw w1.
have p0 : 0 < (p : R) by rewrite divr_gt0 ?ltr0n.
have c0 : 0 <= c := real_power_nonnegative _ _.
have w0 := le_trans u0 (ltW uw).
have w_sq : w^+2 <= 1.
  by rewrite -[1 in leRHS](@expr1n R 2) (ler_sqr w0 ler01).
have low0 : 0 <= 1-w^+2 by rewrite subr_ge0.
have sq_compare : u^+2 < w^+2 by rewrite (ltr_sqr u0 w0).
have base_compare : 1-w^+2 < 1-u^+2 by rewrite ltrD2l ltrN2.
have first := @real_power_strict_monotone R (1-w^+2) (1-u^+2) p low0 base_compare p0.
have powers : u^+n <= w^+n.
  exact: (lerXn2r n u0 w0 (ltW uw)).
have times : c*u^+n <= c*w^+n := ler_wpM2l c0 powers.
have second : -(c*w^+n) <= -(c*u^+n) by lra.
exact: ltr_leD first second.
Qed.

Theorem menne_3_12_additional_layer_minimum_height (lambda u : R) :
  (0 < n)%N -> @menne_3_12_lambda R n delta2 s0 lambda ->
  0 <= u <= 1 -> F u <= 1-delta2 -> lambda <= u.
Proof.
move=> n0 [/andP [l0 l1] equation] /andP [u0 u1] bound.
have value : F lambda = 1-delta2 by rewrite equation addrK.
rewrite leNgt; apply/negP=> smaller.
have strict := @menne_3_12_layer_volume_strict_decrease u lambda n0 u0 smaller (ltW l1).
by move: (lt_le_trans strict bound); rewrite value ltxx.
Qed.

End MultilayerConeRadius.
