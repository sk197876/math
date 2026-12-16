(** Kolasiński, Lemma 10.13(1), from eq:comparison-smooth:integral
    to eq:comparison-smooth:difference. The chosen Taylor scale
    gives the stated decay for both terms of the derivative estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import RealPower RealPowerContinuity RealPowerPositiveBaseIterate RealPowerSuccessor
  RealPowerExponentOrder RealPowerDivision.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ComparisonDyadicInterpolationScale.
Variables (R : realType) (d k a b s M : R).
Local Notation q := (k/d).
Local Notation h := (real_power s q/8).
Local Notation pow := real_power.

Theorem mk2_10_13_comparison_interpolation_scale :
  0 < k -> 0 < d -> 0 <= a <= d -> d <= b -> 0 < s <= 1 -> 0 <= M ->
  0 < h <= 1/8 /\
  pow h (-a)*(M*pow s (2*k)) + pow h b*M <= M*(pow 8 d+1)*pow s k.
Proof.
move=> k0 d0 /andP[a0 ad] db /andP[s0 s1] M0.
have q0 : 0 < q := divr_gt0 k0 d0.
have eight0 : (0:R) < 8 by rewrite ltr0n.
have inv_eight0 : (0:R) <= 8^-1 by rewrite invr_ge0 ltW.
have power_s0 : 0 < pow s q := @real_power_strictly_positive R s q s0.
have power_s1 : pow s q <= 1.
  rewrite -[leRHS](real_power_one_base q).
  exact: (@real_power_monotone R s 1 q (ltW s0) s1 q0).
split.
- apply/andP; split; first exact: divr_gt0 power_s0 eight0.
  have bound := @ler_wpM2r R 8^-1 inv_eight0 _ _ power_s1.
  exact bound.
have qd : q*d = k by rewrite divfK ?gt_eqF.
have aq : q*a <= k.
  by have bound := @ler_wpM2l R q (ltW q0) a d ad; rewrite qd in bound.
have bq : k <= q*b.
  by have bound := @ler_wpM2l R q (ltW q0) d b db; rewrite qd in bound.
have factor e : pow h e = pow s (q*e)*pow 8 (-e).
  rewrite (@real_power_product R (pow s q) (8:R)^-1 e (ltW power_s0) inv_eight0).
  by rewrite (@real_power_positive_base_iterate R s q e s0) (@real_power_inverse_base R 8 e eight0)
    (@real_power_negative_exponent R 8 e eight0).
have e1 : k <= q*(-a)+2*k by rewrite mulrN; lra.
have first_power := @real_power_exponent_order_below_one R s k (q*(-a)+2*k) (ltW s0) s1 k0 e1.
have second_power := @real_power_exponent_order_below_one R s k (q*b) (ltW s0) s1 k0 bq.
have first_factor : pow 8 a <= pow 8 d :=
  @real_power_exponent_order_above_one R 8 a d ltac:(by rewrite ler1n) ad.
have second_factor : pow 8 (-b) <= 1.
  rewrite -[leRHS](real_power_zero_exponent 8).
  apply: real_power_exponent_order_above_one; first by rewrite ler1n.
  by rewrite oppr_le0; exact: le_trans (ltW d0) db.
have first : pow h (-a)*(M*pow s (2*k)) <= M*pow 8 d*pow s k.
  rewrite factor opprK.
  have regroup : (pow s (q*(-a))*pow 8 a)*(M*pow s (2*k)) =
      M*(pow 8 a*(pow s (q*(-a))*pow s (2*k))) by ring.
  rewrite regroup -real_power_add_exponents_positive // -[M*pow 8 d*pow s k]mulrA.
  apply: (@ler_wpM2l R M M0).
  exact: ler_pM (real_power_nonnegative 8 a) (real_power_nonnegative s (q*(-a)+2*k)) first_factor first_power.
have second : pow h b*M <= M*pow s k.
  rewrite factor (mulrC (pow s (q*b)*pow 8 (-b)) M); apply: (@ler_wpM2l R M M0).
  have bound := ler_pM (real_power_nonnegative s (q*b)) (real_power_nonnegative 8 (-b)) second_power second_factor.
  by rewrite mulr1 in bound.
have add := lerD first second.
have total : M*pow 8 d*pow s k+M*pow s k = M*(pow 8 d+1)*pow s k by ring.
by rewrite total in add.
Qed.

End ComparisonDyadicInterpolationScale.
