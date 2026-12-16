(** Menne (2012), proof of Lemma 6.3, p. 38. Insert the volume
    estimates into the local mean estimate and the two Hölder
    inequalities to obtain the constants for the finite cover. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals lra ring.
From Federer Require Import RealPower RealPowerDivision RealPowerExponentOrder RealPowerContinuity RealPowerSuccessor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InterpolationPatchConstants.
Variables (R : realType) (m : nat).
Variables (lambda omega rho v w zeta s xi q Gamma F D L : R).
Local Notation c := ((2:R)^+m.+1).
Local Notation h := (zeta^-1-s^-1).
Local Notation j := (q^-1-xi^-1).

Theorem menne_6_3_patch_constants :
  0 < lambda -> 0 < omega -> 0 < rho -> omega*rho^+m = c*lambda ->
  lambda <= w -> w <= v -> v <= c*lambda -> 1 <= zeta <= s -> 1 <= xi <= q ->
  0 <= Gamma -> 0 <= D -> 0 <= L ->
  F <= (Gamma*(2*rho)^+m/w)*(real_power v h*D) +
    (real_power v q^-1/real_power w xi^-1)*L ->
  F <= (Gamma*omega^-1*(2:R)^+(3 * m + 2))*real_power lambda h*D +
    c*real_power lambda j*L.
Proof.
move=> lambda0 omega0 rho0 volume lambda_w w_v v_cap /andP[zeta1 zeta_s] /andP[xi1 xi_q]
  Gamma0 D0 L0 local.
have w0 := lt_le_trans lambda0 lambda_w.
have v0 := lt_le_trans w0 w_v.
have zeta0 := lt_le_trans ltr01 zeta1.
have s0 := lt_le_trans zeta0 zeta_s.
have xi0 := lt_le_trans ltr01 xi1.
have q0 := lt_le_trans xi0 xi_q.
have h0 : 0 <= h by rewrite subr_ge0 lef_pV2 ?posrE.
have h1 : h <= 1.
  have inv_s0 : 0 <= s^-1 by rewrite invr_ge0 ltW.
  have inv_zeta : zeta^-1 <= 1 by rewrite invf_le1.
  have enlarge : (1:R) <= 1+s^-1 by rewrite lerDl.
  by rewrite lerBlDr; exact: le_trans inv_zeta enlarge.
have c1 : 1 <= c by apply: exprn_ege1; rewrite ler1n.
have c0 := lt_le_trans ltr01 c1.
have h_v : real_power v h <= c*real_power lambda h.
  have h_bound : real_power v h <= real_power (c*lambda) h.
    case: (eqVneq h 0)=> [->|h_ne]; first by rewrite !real_power_zero_exponent.
    apply: real_power_monotone=> //; [exact: ltW v0|by rewrite lt_def h_ne h0].
  apply: le_trans h_bound _.
  rewrite (@real_power_product R c lambda h (ltW c0) (ltW lambda0)).
  apply: (@ler_wpM2r R (real_power lambda h) (real_power_nonnegative _ _)).
  have compare := @real_power_exponent_order_above_one R c h 1 c1 h1.
  by rewrite (real_power_one_exponent (ltW c0)) in compare.
have f_v : real_power v q^-1 <= c*real_power lambda q^-1.
  have inv_q0 : 0 < q^-1 by rewrite invr_gt0.
  have h_bound := @real_power_monotone R v (c*lambda) q^-1 (ltW v0) v_cap inv_q0.
  apply: le_trans h_bound _.
  rewrite (@real_power_product R c lambda q^-1 (ltW c0) (ltW lambda0)).
  apply: (@ler_wpM2r R (real_power lambda q^-1) (real_power_nonnegative _ _)).
  have iq1 : q^-1 <= 1 by rewrite invf_le1 //; exact: le_trans xi1 xi_q.
  have compare := @real_power_exponent_order_above_one R c q^-1 1 c1 iq1.
  by rewrite (real_power_one_exponent (ltW c0)) in compare.
have lower : real_power lambda xi^-1 <= real_power w xi^-1.
  have inv_xi0 : 0 < xi^-1 by rewrite invr_gt0.
  exact: (@real_power_monotone R _ _ _ (ltW lambda0) lambda_w inv_xi0).
have low0 := real_power_strictly_positive xi^-1 lambda0.
have upper := lt_le_trans low0 lower.
have h_L : real_power v q^-1/real_power w xi^-1 <= c*real_power lambda j.
  have inv_bound : (real_power w xi^-1)^-1 <= (real_power lambda xi^-1)^-1.
    by rewrite lef_pV2 ?posrE.
  have iw0 : 0 <= (real_power w xi^-1)^-1 by rewrite invr_ge0 ltW.
  have scaled := ler_pM (real_power_nonnegative v q^-1) iw0 f_v inv_bound.
  have ratio : real_power lambda q^-1 / real_power lambda xi^-1 = real_power lambda j.
    by rewrite -(@real_power_negative_exponent R lambda xi^-1 lambda0)
      -(@real_power_add_exponents_positive R lambda q^-1 (-xi^-1) lambda0).
  by rewrite -(mulrA c) ratio in scaled.
have radius : (2*rho)^+m = ((2:R)^+m*c*omega^-1)*lambda.
  have rpow : rho^+m = (c*lambda)*omega^-1.
    by rewrite -volume mulrAC mulfV ?gt_eqF // mul1r.
  rewrite exprMn rpow; ring.
pose factor := Gamma*(2:R)^+m*c*omega^-1.
have factor0 : 0 <= factor.
  have inv_omega0 : 0 <= omega^-1 by rewrite invr_ge0 ltW.
  rewrite /factor; apply: mulr_ge0 inv_omega0.
  apply: mulr_ge0 (ltW c0); exact: mulr_ge0 Gamma0 (exprn_ge0 m (ler0n R 2)).
have h_D : Gamma*(2*rho)^+m/w <= factor.
  rewrite ler_pdivrMr // radius.
  have lhs : Gamma*(((2:R)^+m*c*omega^-1)*lambda) = factor*lambda by rewrite /factor; ring.
  rewrite lhs; exact: (@ler_wpM2l R factor factor0 _ _ lambda_w).
apply: le_trans local _; apply: lerD; last exact: (@ler_wpM2r R L L0 _ _ h_L).
have estimate := ler_pM (divr_ge0 (mulr_ge0 Gamma0 (exprn_ge0 _ (mulr_ge0 (ler0n R 2) (ltW rho0)))) (ltW w0))
  (real_power_nonnegative _ _) h_D h_v.
have regroup : factor*(c*real_power lambda h) = (Gamma*omega^-1*(2:R)^+(3 * m + 2))*real_power lambda h.
  have expo : (3 * m + 2 = m+m.+1+m.+1)%N.
    by rewrite !mulSn mul0n addn0 addn2 !addnS !addnA.
  rewrite {1}expo !exprD /factor; ring.
rewrite regroup in estimate.
rewrite !mulrA.
exact: (@ler_wpM2r R D D0 _ _ estimate).
Qed.

End InterpolationPatchConstants.
