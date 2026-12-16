(** Kolasiński, Lemma 10.5. Take the square root of the large-ball
    derivative estimate and insert the comparison tilt bound by the
    height envelope at the same scale. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import RealPower.
From MK2 Require Import DecayHeightNormalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma mk2_10_5_scale_comparison_energy (R : realType) (m : nat)
    (s C H zeta xi E : R) :
  0 < s -> 0 <= C -> 0 <= H -> 0 <= xi <= H*zeta -> 0 <= E -> E^+2 <= C*s^+m*xi^+2 ->
  E <= (Num.sqrt C*H)*Num.sqrt (s^+m)*zeta /\
  real_power s (- (m%:R/2))*E <= (Num.sqrt C*H)*zeta.
Proof.
move=> s0 C0 H0 /andP[xi0 xi_cap] E0 estimate.
have power0 : 0 <= s^+m := exprn_ge0 _ (ltW s0).
have root0 : 0 <= Num.sqrt (s^+m) := sqrtr_ge0 _.
have Croot0 : 0 <= Num.sqrt C := sqrtr_ge0 _.
have root_bound : E <= Num.sqrt (C*s^+m*xi^+2).
  rewrite -(ger0_norm E0) -sqrtr_sqr.
  by rewrite ler_sqrt ?exprn_ge0 ?mulr_ge0.
rewrite (@sqrtrM R _ _ (mulr_ge0 C0 power0)) (@sqrtrM R _ _ C0) sqrtr_sqr (ger0_norm xi0) in root_bound.
split.
- have h := @ler_wpM2l R (Num.sqrt C*Num.sqrt (s^+m)) (mulr_ge0 Croot0 root0) _ _ xi_cap.
  have reorder : (Num.sqrt C*Num.sqrt (s^+m))*(H*zeta) = (Num.sqrt C*H)*Num.sqrt (s^+m)*zeta by ring.
  rewrite reorder in h.
  exact (le_trans root_bound h).
have h := @mk2_9_24_normalised_square_root R m s (E^+2) C xi s0 (sqr_ge0 E) C0 xi0 estimate.
rewrite sqrtr_sqr (ger0_norm E0) in h.
have rest := @ler_wpM2l R (Num.sqrt C) Croot0 _ _ xi_cap.
by rewrite mulrA in rest; exact: le_trans h rest.
Qed.
