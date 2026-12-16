(** Menne (2012), proof of Lemma 6.3, pp. 37–38. The
    radius is chosen so that a full local ball has measure
    2^(m+1) lambda and its half-radius ball has measure
    2 lambda. This is the scale used to apply Lemma 6.1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import EuclideanBallVolume RealPower RealPowerDivision RealPowerContinuity
  RealPowerSuccessor RealPowerPositiveBaseIterate RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InterpolationCoverScale.
Variables (R : realType) (m : nat) (lambda : R).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation power := real_power.
Local Notation invm := ((m%:R : R)^-1).

Definition menne_6_3_cover_scale := power ((2:R)^+m.+1*lambda/omega) invm.
Local Notation rho := menne_6_3_cover_scale.

Theorem menne_6_3_cover_scale_calculation (r : R) :
  (0 < m)%N -> 0 < lambda -> 0 < r -> lambda <= omega*r^+m/2 ->
  rho = power lambda invm*power omega (-invm)*power 2 (1+invm) /\
  0 < rho <= 2*r /\ omega*rho^+m = (2:R)^+m.+1*lambda /\ omega*(rho/2)^+m = 2*lambda.
Proof.
move=> dim lambda0 r0 upper.
have m0 : 0 < (m%:R : R) by rewrite ltr0n.
have two0 := @ltr0n R 2.
have two_power0 : 0 < (2:R)^+m.+1 := exprn_gt0 _ two0.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
have quotient0 : 0 < (2:R)^+m.+1*lambda/omega := divr_gt0 (mulr_gt0 two_power0 lambda0) omega0.
have rho0 : 0 < rho := real_power_strictly_positive _ quotient0.
have theta : rho^+m = (2:R)^+m.+1*lambda/omega.
  rewrite -(@real_power_natural_exponent R rho m (ltW rho0)).
  exact: (@real_power_inverse_power R _ _ (ltW quotient0) m0).
have scope : omega*rho^+m = (2:R)^+m.+1*lambda.
  by rewrite theta (mulrC omega) divfK ?gt_eqF.
have half : omega*(rho/2)^+m = 2*lambda.
  rewrite exprMn exprVn mulrA scope (exprS (2:R) m); field.
  by rewrite gt_eqF ?exprn_gt0.
have radius : rho <= 2*r.
  have pair0 := mulr_ge0 (ltW two0) (ltW r0).
  rewrite -(@ler_pXn2r R m dim _ _ (ltW rho0) pair0).
  rewrite theta exprMn ler_pdivrMr //.
  have order : 2*lambda <= omega*r^+m.
    by move: upper; rewrite ler_pdivlMr // mulrC.
  have change_left : (2:R)^+m.+1*lambda = (2:R)^+m*(2*lambda) by rewrite (exprS (2:R) m); ring.
  have change_right : ((2:R)^+m*r^+m)*omega = (2:R)^+m*(omega*r^+m) by ring.
  rewrite change_left change_right.
  exact: (@ler_wpM2l R _ (exprn_ge0 _ (ltW two0)) _ _ order).
split; last by rewrite rho0 radius scope half.
rewrite /menne_6_3_cover_scale (@real_power_product R ((2:R)^+m.+1*lambda) omega^-1 invm)
  ?mulr_ge0 ?exprn_ge0 ?invr_ge0 ?ltW //.
rewrite (@real_power_product R ((2:R)^+m.+1) lambda invm (ltW two_power0) (ltW lambda0)).
rewrite (@real_power_inverse_base R omega invm omega0) -(@real_power_negative_exponent R omega invm omega0).
rewrite -(@real_power_natural_exponent R 2 m.+1 (ltW two0)) real_power_positive_base_iterate //.
have exponent : ((m.+1%:R : R)*invm) = 1+invm.
  have next : (m.+1%:R : R) = m%:R+1 by rewrite -addn1 natrD natr1.
  by rewrite next mulrDl mul1r mulfV ?gt_eqF.
by rewrite exponent; ring.
Qed.

End InterpolationCoverScale.
