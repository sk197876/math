(** Giusti (2003), Theorem 2.14, (2.52), p. 67.
    Write the John–Nirenberg weak bound in the endpoint convention
    of the second Marcinkiewicz theorem. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealPower RealPowerContinuity RealPowerDivision.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Lemma giusti_2_14_weak_scale (R : realType) (q t C B b : R) :
  0 < q -> 0 < t -> 0 <= C -> 0 <= B -> 0 <= b ->
  C * real_power (B * real_power b q^-1 / t) q =
  (real_power (real_power C q^-1 * B) q / real_power t q) * b.
Proof.
move=> hq ht hC hB hb.
have hT : 0 <= t^-1 by rewrite invr_ge0 ltW.
have hBQ := mulr_ge0 hB (real_power_nonnegative b q^-1).
have eB := @real_power_product R B (real_power b q^-1) q hB (real_power_nonnegative _ _).
have eC := @real_power_product R (real_power C q^-1) B q (real_power_nonnegative _ _) hB.
rewrite (@real_power_product R (B*real_power b q^-1) t^-1 q hBQ hT) eB eC
  !real_power_inverse_power // real_power_inverse_base //.
ring.
Qed.
