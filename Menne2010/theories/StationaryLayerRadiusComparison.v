(** Menne (2010), proof of Lemma 3.7, p. 383.
    A plane at positive distance from the origin makes a strictly
    smaller contribution to the normalized mass at a smaller radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra ring.
From Federer Require Import RealPower RealPowerContinuity RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [menne_3_7_layer_radius_strict]: Menne (2010), proof
    of Lemma 3.7, p. 383. This is the displayed strict inequality
    when the height of the slice is positive. *)
Lemma menne_3_7_layer_radius_strict (R : realType) (n : nat) (r d : R) :
  (0 < n)%N -> 0 < d <= r -> r < 1 ->
  real_power (r^+2 - d^+2) (n%:R/2) <
    real_power (1 - d^+2) (n%:R/2) * r^+n.
Proof.
move=> n0 /andP [d0 dr] r1.
have r0 := lt_le_trans d0 dr.
have d1 := le_lt_trans dr r1.
have exponent0 : 0 < (n%:R / 2 : R) by rewrite divr_gt0 ?ltr0n //; lra.
have square_lt_one (x : R) : 0 <= x -> x < 1 -> x^+2 < 1.
  move=> x0 x1.
  have pos_x : x \in Num.nneg := x0.
  have pos_one : (1 : R) \in Num.nneg := ler01.
  by rewrite -[1 in ltRHS](expr1n _ 2) (ltr_sqr pos_x pos_one).
have r_sq := square_lt_one _ (ltW r0) r1.
have d_sq := square_lt_one _ (ltW d0) d1.
have lhs0 : 0 <= r^+2 - d^+2.
  by rewrite subr_ge0 (ler_sqr (ltW d0) (ltW r0)).
have rhs0 : 0 <= 1 - d^+2 by rewrite subr_ge0 ltW.
have strict : r^+2 - d^+2 < (1 - d^+2) * r^+2.
  rewrite -subr_gt0.
  have -> : (1 - d^+2) * r^+2 - (r^+2 - d^+2) = d^+2 * (1-r^+2) by ring.
  by rewrite mulr_gt0 ?exprn_gt0 ?subr_gt0.
have bound := real_power_strict_monotone lhs0 strict exponent0.
rewrite real_power_product ?sqr_ge0 // in bound.
rewrite real_power_square_half ?ltW ?ltr0n // real_power_natural_exponent ?ltW // in bound.
Qed.
