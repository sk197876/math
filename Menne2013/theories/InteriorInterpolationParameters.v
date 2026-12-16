(** Menne (2013), Lemma 3.6, p. 725. Select an interpolation
    radius small enough for Simon's absorption threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealPower RealPowerContinuity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Lemma menne_3_6_interpolation_absorption_parameter (R : realType) (gamma C epsilon : R) :
  0 < gamma -> 0 <= C -> 0 < epsilon ->
  exists eta : R, 0 < eta < 1/4 /\ C*real_power eta gamma <= epsilon.
Proof.
move=> hg hC he.
pose e := epsilon/(1+C).
have hD : 0 < 1+C by lra.
have he0 : 0 < e by rewrite /e divr_gt0.
have hT : 0 < real_power e gamma^-1 by rewrite real_power_strictly_positive.
pose eta := Num.min (1/8:R) (real_power e gamma^-1).
have hE0 : 0 < eta by rewrite /eta lt_min hT andbT divr_gt0 ?ltr0n.
have hE1 : eta < 1/4.
  have hEta : eta <= (1/8:R) by rewrite /eta ge_min lexx.
  apply: le_lt_trans hEta _.
  by lra.
exists eta; split; first by rewrite hE0 hE1.
have hEta : eta <= real_power e gamma^-1 by rewrite /eta ge_min lexx orbT.
have h := real_power_monotone (ltW hE0) hEta hg.
have hg0 : 0 < gamma^-1 by rewrite invr_gt0.
have e' := @real_power_root_cancel R e gamma^-1 (ltW he0) hg0.
rewrite invrK in e'.
rewrite e' in h.
apply: le_trans (ler_wpM2l hC h) _.
have e'' : C*e=epsilon*(C/(1+C)) by rewrite /e; ring.
have hFrac : C/(1+C) <= 1 by rewrite (ler_pdivrMr _ _ hD) mul1r lerDr ler01.
have hMul := ler_wpM2l (ltW he) hFrac.
rewrite e''.
by rewrite mulr1 in hMul.
Qed.
