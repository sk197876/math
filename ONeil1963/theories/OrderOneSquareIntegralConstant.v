(** O'Neil (1963), Theorem 2.6. In the principal exponent-two
    case, the integral estimate has the expected homogeneity
    in the input power integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals ring.
From Federer Require Import RealPower RealPowerContinuity RealPowerSuccessor PowerCoverDensityScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section OrderOneSquareIntegralConstant.
Variables (R : realType) (p K A : R).
Local Notation power := (@real_power R).
Local Notation C := (2*K*(p/(p-1))).
Local Notation B := (power 2 p*(power K p*(power (p/(p-1)) p*A))).

Theorem oneil_2_6_square_integral_constant :
  1 < p -> p < 2 -> 0 <= K -> 0 <= A ->
  power (power ((p/2)*B) p^-1) (2-p) * B <= C^+2 * power A (2/p).
Proof.
move=> p1 p2 K0 A0.
have p0 := lt_trans ltr01 p1.
have p_inv0 : 0 < p^-1 by rewrite invr_gt0.
have two0 := ltr0n R 2.
have gap0 : 0 < 2-p by rewrite subr_gt0.
have quotient0 : 0 <= p/(p-1).
  apply: divr_ge0 (ltW p0) _.
  by rewrite subr_ge0 ltW.
have C0 := mulr_ge0 (mulr_ge0 (ltW two0) K0) quotient0.
have B0 := mulr_ge0 (real_power_nonnegative 2 p)
  (mulr_ge0 (real_power_nonnegative K p) (mulr_ge0 (real_power_nonnegative (p/(p-1)) p) A0)).
have half0 := divr_ge0 (ltW p0) (ltW two0).
have half_le : p/2 <= 1 by rewrite ler_pdivrMr // mul1r ltW.
have scaled : (p/2)*B <= B by move: (ler_wpM2r B0 half_le); rewrite mul1r.
have root_compare := @real_power_monotone R _ _ p^-1 (mulr_ge0 half0 B0) scaled p_inv0.
have raised : power (power ((p/2)*B) p^-1) (2-p) <= power (power B p^-1) (2-p).
  exact: (@real_power_monotone R _ _ (2-p) (real_power_nonnegative _ _) root_compare gap0).
have raised_product : power (power ((p/2)*B) p^-1) (2-p)*B <= power (power B p^-1) (2-p)*B.
  exact: (@ler_wpM2r R B B0 _ _ raised).
have exponent : p^-1*(2-p)+1 = 2/p by field; rewrite ?(gt_eqF p0).
have combined : power (power B p^-1) (2-p)*B=power B (2/p).
  have right_eq : power (power B p^-1) (2-p) * B = power B (p^-1*(2-p)) * power B 1.
    by rewrite real_power_positive_iterate // real_power_one_exponent.
  rewrite right_eq.
  rewrite -(@real_power_nonnegative_exponents_add R B (p^-1*(2-p)) 1 B0
    (mulr_ge0 (ltW p_inv0) (ltW gap0)) ler01).
  by rewrite exponent.
have factor : B = power C p*A.
  rewrite (@real_power_product R (2*K) (p/(p-1)) p (mulr_ge0 (ltW two0) K0) quotient0).
  rewrite (@real_power_product R 2 K p (ltW two0) K0).
  by rewrite !mulrA.
have identity : power (power B p^-1) (2-p) * B = C^+2 * power A (2/p).
  rewrite combined factor real_power_product ?real_power_nonnegative //.
  rewrite real_power_positive_iterate // ?divr_gt0 //.
  have cancel : p*(2/p) = 2 by field; rewrite ?(gt_eqF p0).
  by rewrite cancel real_power_two.
by rewrite -identity; exact: raised_product.
Qed.

End OrderOneSquareIntegralConstant.
