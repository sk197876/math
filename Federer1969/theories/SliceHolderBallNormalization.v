(** Federer (1969), 4.3.10, p. 448: divide the sum of
    the two integrated bounds by the volumes of the
    midpoint ball and the ball defining each slice. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals lra ring.
From Federer Require Import RealPower RealPowerContinuity RealPowerNaturalHausdorff
  RealPowerSuccessor SliceHolderTimeIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [slice_holder_ball_normalization]: the
    coefficient calculation in Federer 4.3.10, p. 448.
    The exponent of r in the time integral is j+delta
    for transverse dimension j+1. *)
Lemma slice_holder_ball_normalization (R : realType) j (A d rho gamma delta lambda : R) :
  0 < A -> 0 < d -> 0 < rho -> 0 < delta ->
  let r := d/2 in
  let V := A*r^+j.+1 in
  let W := A*rho^+j.+1 in
  let C := A^+2*gamma*rho^+j.+1*real_power r (j.+1%:R-1+delta)/delta in
  (2*(2*r*lambda)*C)/V/W =
    lambda * real_power 2 (2-delta) * gamma / delta * real_power d delta.
Proof.
move=> hA hd hRho hDelta r V W C.
have hr : 0 < r by rewrite /r divr_gt0 // ltr0n.
have hRP : real_power r (j.+1%:R-1+delta) = r^+j * real_power r delta.
  have -> : (j.+1%:R-1+delta : R) = j%:R+delta by rewrite -addn1 natrD addrK.
  by rewrite real_power_add_exponents_positive // real_power_natural_exponent ?ltW.
have hMid := @slice_holder_midpoint_power R d delta hd.
have he : (2*(2*r*lambda)*C)/V/W = lambda*gamma/delta*(4*real_power r delta).
  rewrite /C /V /W hRP !exprS.
  have hrJ : 0 < r^+j := exprn_gt0 j hr.
  have hRhoJ : 0 < rho^+j := exprn_gt0 j hRho.
  clear - hA hr hRho hDelta hrJ hRhoJ.
  field; by repeat split; rewrite ?gt_eqF.
rewrite he /r hMid; ring.
Qed.
