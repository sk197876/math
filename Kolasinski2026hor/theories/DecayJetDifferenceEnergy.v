(** Kolasiński, Lemma 10.5, equation (diff-L2) and the Poincaré
    estimate for the values. Both bounds use the same gradient
    error and height envelope at scale 2^10 s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import RealPower.

From MK2 Require Import DecayJetEnergyScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma mk2_10_5_normalised_difference_energy (R : realType) (m : nat)
    (s C H zeta xi E G V : R) :
  0 < s -> 0 <= C -> 0 <= H -> 0 <= xi <= H*zeta -> 0 <= E ->
  E^+2 <= C*s^+m*xi^+2 -> G <= 6*E -> V <= (32+64)*2*3*s*E ->
  let c := Num.sqrt C*H in
  0 <= c /\ real_power s (- (m%:R/2))*G <= 6*c*zeta /\
  V <= ((32+64)*2*3*c)*s*Num.sqrt (s^+m)*zeta.
Proof.
move=> s0 C0 H0 tilt E0 energy gradient value c.
have [unscaled scaled] := @mk2_10_5_scale_comparison_energy R m s C H zeta xi E
  s0 C0 H0 tilt E0 energy.
split; first exact (mulr_ge0 (sqrtr_ge0 C) H0).
split.
- have p0 := real_power_nonnegative s (- (m%:R/2)).
  apply: le_trans (@ler_wpM2l R _ p0 _ _ gradient) _.
  have e : real_power s (- (m%:R/2))*(6*E) = 6*(real_power s (- (m%:R/2))*E) by ring.
  rewrite e -mulrA.
  exact: (@ler_wpM2l R 6 (ler0n R 6) _ _ scaled).
apply: le_trans value _.
have a0 : 0 <= (32+64)*2*3*s by rewrite !mulr_ge0 ?addr_ge0 ?ler0n ?ltW.
apply: le_trans (@ler_wpM2l R _ a0 _ _ unscaled) _.
change ((32+64)*2*3*s*(c*Num.sqrt (s^+m)*zeta) <= ((32+64)*2*3*c)*s*Num.sqrt (s^+m)*zeta).
have e : (32+64)*2*3*s*(c*Num.sqrt (s^+m)*zeta) = ((32+64)*2*3*c)*s*Num.sqrt (s^+m)*zeta by ring.
by rewrite e.
Qed.
