(** Zygmund, Trigonometric Series I (1959), Chapter I, (9.16).
    The weighted Hardy inequality. The powers used in Hölder's
    inequality after integration by parts have the same product
    as the derivative term in that integration. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import RealPower RealPowerPositiveBaseIterate RealPowerSuccessor RealPowerContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section WeightedHardyPower.
Variables (R : realType) (r s : R).

Theorem zygmund_I_9_16_holder_factors (x F f : R) :
  1 < r -> 0 < x -> 0 <= F -> 0 <= f ->
  real_power (real_power x s*real_power f r) r^-1 *
    real_power (real_power x (s-r)*real_power F r) ((r-1)/r) =
  real_power x (s-r+1)*real_power F (r-1)*f.
Proof.
move=> r1 x0 F0 f0.
have r0 := lt_trans ltr01 r1.
have r'_0 : 0 < (r-1)/r by rewrite divr_gt0 // subr_gt0.
have nonzero : r != 0 by rewrite gt_eqF.
rewrite !real_power_product ?real_power_nonnegative //.
rewrite (@real_power_positive_base_iterate R x s r^-1 x0)
  (@real_power_positive_base_iterate R x (s-r) ((r-1)/r) x0)
  (real_power_root_cancel f0 r0) (@real_power_positive_iterate R F r ((r-1)/r) F0 r0 r'_0).
have cancel : r*((r-1)/r)=r-1 by rewrite mulrCA mulfV ?mulr1.
rewrite cancel.
have regroup :
  (real_power x (s*r^-1)*f)*(real_power x ((s-r)*((r-1)/r))*real_power F (r-1)) =
  (real_power x (s*r^-1)*real_power x ((s-r)*((r-1)/r)))*real_power F (r-1)*f by ring.
rewrite regroup -real_power_add_exponents_positive //.
have exponent : s*r^-1+(s-r)*((r-1)/r)=s-r+1.
  by field; rewrite gt_eqF.
by rewrite exponent.
Qed.

Theorem zygmund_I_9_16_boundary_power (x f : R) :
  1 < r -> 0 < x -> 0 <= f ->
  real_power x (s-r+1)*real_power f r =
    real_power (f*real_power x (-((r-1-s)/r))) r.
Proof.
move=> r1 x0 f0.
have r0 := lt_trans ltr01 r1.
have nonzero : r != 0 by rewrite gt_eqF.
rewrite real_power_product ?real_power_nonnegative // real_power_positive_base_iterate //.
have exponent : -((r-1-s)/r)*r=s-r+1.
  by rewrite mulNr divfK //; ring.
by rewrite exponent mulrC.
Qed.

Theorem zygmund_I_9_16_absorb_holder (A D : R) :
  1 < r -> s < r-1 -> 0 <= A -> 0 <= D ->
  D <= (r/(r-1-s))*real_power A r^-1*real_power D ((r-1)/r) ->
  D <= real_power (r/(r-1-s)) r*A.
Proof.
move=> r1 s_max A0 D0 upper.
have r0 := lt_trans ltr01 r1.
have C0 : 0 < r/(r-1-s) by rewrite divr_gt0 // subr_gt0.
case: (eqVneq D 0)=> [->|D_neq].
  exact: mulr_ge0 (real_power_nonnegative _ _) A0.
have D_pos : 0 < D by rewrite lt_neqAle eq_sym D_neq D0.
have exponent : r^-1+(r-1)/r = 1.
  by field; rewrite gt_eqF.
have split_power : real_power D r^-1*real_power D ((r-1)/r)=D.
  by rewrite -real_power_add_exponents_positive // exponent real_power_one_exponent.
have last_pos := real_power_strictly_positive ((r-1)/r) D_pos.
rewrite -{1}split_power ler_pM2r // in upper.
have arrow := @real_power_monotone R _ _ r (real_power_nonnegative _ _) upper r0.
by rewrite (real_power_inverse_power D0 r0)
  (real_power_product r (ltW C0) (real_power_nonnegative A r^-1)) (real_power_inverse_power A0 r0) in arrow.
Qed.

Lemma zygmund_I_9_16_truncated_holder_bound (A D E : R) :
  1 < r -> s < r-1 -> 0 <= A -> 0 <= D -> 0 <= E ->
  D <= E+(r/(r-1-s))*real_power A r^-1*real_power D ((r-1)/r) ->
  D <= Num.max (2*E) (real_power (2*(r/(r-1-s))) r*A).
Proof.
move=> r1 s_max A0 D0 E0 estimate.
have r0 := lt_trans ltr01 r1.
pose C := r/(r-1-s).
have C0 : 0 < C by rewrite /C divr_gt0 // subr_gt0.
case: (leP D (2*E))=> small.
  by apply: le_trans small _; rewrite le_max lexx.
have remaining : D <= 2*(C*real_power A r^-1*real_power D ((r-1)/r)).
  rewrite /C; lra.
pose A2 := real_power (2:R) r*A.
have A20 : 0 <= A2 := mulr_ge0 (real_power_nonnegative _ _) A0.
have A2_root : real_power A2 r^-1 = 2*real_power A r^-1.
  by rewrite /A2 real_power_product ?real_power_nonnegative // (real_power_root_cancel _ r0) ?ler0n.
have improved : D <= C*real_power A2 r^-1*real_power D ((r-1)/r).
  rewrite A2_root.
  have equal : C*(2*real_power A r^-1)*real_power D ((r-1)/r) =
      2*(C*real_power A r^-1*real_power D ((r-1)/r)) by ring.
  by rewrite equal.
have absorbed := @zygmund_I_9_16_absorb_holder A2 D r1 s_max A20 D0 improved.
have upper : D <= real_power (2*C) r*A.
  have equal : real_power (2*C) r*A=real_power C r*A2.
    rewrite real_power_product ?ler0n ?ltW // /A2; ring.
  by rewrite equal.
by apply: le_trans upper _; rewrite /C le_max lexx orbT.
Qed.

End WeightedHardyPower.
