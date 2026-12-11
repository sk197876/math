(** Federer (1969), 5.2.2, p. 533. A common finite Hölder
    bound for the derivatives gives a common modulus. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import HolderConstant RealPower RealPowerContinuity EllipticEquicontinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_holder_common_modulus]: supporting
    equicontinuity step in Federer 5.2.2, p. 533.
    The same radius works at every point of the domain. *)
Theorem elliptic_holder_common_modulus (R : realType) (X Y : metricType R)
    (U : set X) (f : nat -> X -> Y) (delta c : R) :
  0 < delta -> (forall i, is_holder_bound U (f i) delta c) ->
  elliptic_uniform_modulus U f.
Proof.
move=> hDelta hHolder x hx e he.
have hc := (hHolder 0%N).1.
have hC : 0 < c+1 by rewrite addrC ltr_pwDl.
pose a := e / (c+1).
have ha : 0 < a by rewrite divr_gt0.
pose d := real_power a delta^-1.
have hd : 0 < d := real_power_strictly_positive delta^-1 ha.
exists d; split=> // i y hy hxy.
have hpow := @real_power_strict_monotone R (mdist x y) d delta
  (mdist_ge0 x y) hxy hDelta.
have hroot : real_power d delta = a by rewrite /d real_power_inverse_power // ltW.
apply: le_lt_trans ((hHolder i).2 x y hx hy) _.
have hFactor : c <= c+1 by rewrite lerDl.
have hCompare := ler_wpM2r (real_power_nonnegative (mdist x y) delta) hFactor.
apply: le_lt_trans hCompare _.
have hCancel : (c+1)*a = e by rewrite /a mulrC divfK ?gt_eqF.
by rewrite -hCancel (ltr_pM2l hC) -hroot.
Qed.
