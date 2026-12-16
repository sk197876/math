(** MK2, proof of Lemma 9.12. Rescale the gradient bound of
    Lemma 8.2 from the outer tilt radius 256s to the
    comparison-solution radius 32s. The resulting coefficient
    is the constant Delta_1 of 9.2. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From MK2 Require Import DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecaySolutionTiltScaling.
Variables (R : realType) (k : nat).
Local Notation q := ((k%:R:R)/2).

Theorem mk2_9_12_comparison_derivative_scale (s : R) :
  (0 < k)%N -> 0 < s ->
  real_power (32*s) (-q)*real_power (256*s) q = real_power 2 (3*k%:R/2).
Proof.
move=> k0 s0.
have q0 : 0 < q by rewrite divr_gt0 ?ltr0n.
have base0 : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
have scale : 256*s = 8*(32*s) by ring.
have product := @real_power_product R 8 (32*s) q (ler0n R 8) (ltW base0).
have power0 := @real_power_strictly_positive R (32*s) q base0.
rewrite scale product (real_power_negative_exponent _ base0) mulrCA mulVf ?gt_eqF // mulr1.
have eight : (8:R) = real_power 2 3.
  by rewrite (@real_power_natural_exponent R 2 3 (ler0n R 2)); ring.
by rewrite eight (@real_power_positive_iterate R 2 3 q) ?ler0n ?ltr0n //; congr (real_power _ _); ring.
Qed.

Theorem mk2_9_12_comparison_derivative_tilt_bound
    (s Gamma0 Gamma2 Gamma8 energy tilt eps : R) :
  (0 < k)%N -> 0 < s -> 0 <= Gamma0 -> 0 <= Gamma2 -> 0 <= Gamma8 ->
  energy <= Gamma8*real_power (256*s) q*tilt -> tilt <= eps ->
  let Delta1 := @mk2_9_2_comparison_derivative_constant R k Gamma0 Gamma2 Gamma8 in
  (Gamma0+Gamma2)*real_power (32*s) (-q)*energy <= Delta1*tilt /\
  Delta1*tilt <= Delta1*eps.
Proof.
move=> k0 s0 G00 G20 G80 bound small Delta1.
have factor0 : 0 <= (Gamma0+Gamma2)*real_power (32*s) (-q).
  exact: mulr_ge0 (addr_ge0 G00 G20) (real_power_nonnegative _ _).
have Delta0 : 0 <= Delta1.
  exact: mulr_ge0 (mulr_ge0 (real_power_nonnegative _ _) (addr_ge0 G00 G20)) G80.
split; last exact (@ler_wpM2l R Delta1 Delta0 tilt eps small).
apply: le_trans (ler_wpM2l factor0 bound) _.
have product : (Gamma0+Gamma2)*real_power (32*s) (-q)*
    (Gamma8*real_power (256*s) q*tilt) =
    (real_power (32*s) (-q)*real_power (256*s) q)*(Gamma0+Gamma2)*Gamma8*tilt by ring.
by rewrite product (mk2_9_12_comparison_derivative_scale k0 s0).
Qed.

End DecaySolutionTiltScaling.
