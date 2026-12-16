(** Kolasiński, Lemma 9.10. The two ranges of the squared tilt
    estimate give the same centred first-moment threshold.
    The two terms in Delta3 are exactly the constants for these
    ranges after Hölder's inequality. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring lra.
From Federer Require Import EuclideanBallVolume RealPower RealPowerHalfNatural.
From MK2 Require Import DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayTiltCalibration.
Variables (R : realType) (k : nat).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Local Notation Delta3 := (@mk2_9_2_small_scale_tilt_constant R k).

Theorem mk2_9_10_squared_tilt_threshold (r rho epsilon c : R) (tilt : \bar R) :
  (0 < k)%N -> 0 < rho -> 0 < epsilon -> Delta3*epsilon <= c ->
  (rho < r -> (tilt < (epsilon^+2*rho^+k)%:E)%E) ->
  (r <= rho -> (tilt <= (((2:R)^+k*epsilon^+2*omega*rho^+k)/(8*k%:R))%:E)%E) ->
  (tilt < ((c^+2/(2*k%:R))*(omega*rho^+k))%:E)%E.
Proof.
move=> k0 rho0 epsilon0 bound inner outer.
have omega0 := (@euclidean_unit_ball_volumeE R k).2.
have k_pos : (0:R) < k%:R by rewrite ltr0n.
have rho_power0 : 0 < rho^+k := exprn_gt0 k rho0.
have power0 : 0 < real_power (2:R) (k%:R/2).
  exact: (@real_power_strictly_positive R 2 (k%:R/2) (ltac:(by rewrite ltr0n))).
have first_max : Num.sqrt (2*k%:R/omega) <= Delta3 by rewrite /mk2_9_2_small_scale_tilt_constant le_max lexx.
have second_max : real_power 2 (k%:R/2) <= Delta3 by rewrite /mk2_9_2_small_scale_tilt_constant le_max lexx orbT.
have first_le := @ler_wpM2r R epsilon (ltW epsilon0) _ _ first_max.
have second_le := @ler_wpM2r R epsilon (ltW epsilon0) _ _ second_max.
have first_nonnegative : 0 <= Num.sqrt (2*k%:R/omega)*epsilon := mulr_ge0 (sqrtr_ge0 _) (ltW epsilon0).
have second_nonnegative : 0 <= real_power 2 (k%:R/2)*epsilon := mulr_ge0 (ltW power0) (ltW epsilon0).
have c0 : 0 <= c := le_trans second_nonnegative (le_trans second_le bound).
have first_square : (2*k%:R/omega)*epsilon^+2 <= c^+2.
  have root_arg0 : 0 <= 2*k%:R/omega by rewrite divr_ge0 ?mulr_ge0 ?ler0n ?ltW.
  by move: (lerXn2r 2 first_nonnegative c0 (le_trans first_le bound)); rewrite exprMn (sqr_sqrtr root_arg0).
have second_square := lerXn2r 2 second_nonnegative c0 (le_trans second_le bound).
have scale2 : (real_power (2:R) (k%:R/2))^+2 = (2:R)^+k.
  by rewrite (@real_power_half_natural R 2 k (ltr0n R 2)) -exprM [(k*2)%N]mulnC exprM sqr_sqrtr ?ler0n.
rewrite exprMn scale2 in second_square.
pose divisor := (2*k%:R:R).
have divisor0 : 0 < divisor := mulr_gt0 (ltr0n R 2) k_pos.
pose mass := omega*rho^+k.
have factor0 : 0 < mass/divisor := divr_gt0 (mulr_gt0 omega0 rho_power0) divisor0.
have factor z : (z/divisor)*mass = z*(mass/divisor) by ring.
rewrite factor.
case: (ltP rho r)=> [near | far].
- apply: lt_le_trans (inner near) _; rewrite lee_fin.
  have compare := @ler_wpM2r R _ (ltW factor0) _ _ first_square.
  have cancel : (2*k%:R/omega*epsilon^+2)*(mass/divisor) = epsilon^+2*rho^+k.
    have rearrange : (divisor/omega*epsilon^+2)*(mass/divisor) =
        (divisor*divisor^-1)*(omega*omega^-1)*(epsilon^+2*rho^+k).
      by rewrite /mass; ring.
    by rewrite -/divisor rearrange !mulfV ?gt_eqF // !mul1r.
  by rewrite cancel in compare.
apply: le_lt_trans (outer far) _; rewrite lte_fin.
pose upper := (2:R)^+k*epsilon^+2*mass/divisor.
have upper0 : 0 < upper by rewrite /upper divr_gt0 ?mulr_gt0 ?exprn_gt0 ?ltr0n ?(mulr_gt0 omega0 rho_power0).
have divide : (2:R)^+k*epsilon^+2*omega*rho^+k/(8*k%:R) = upper/4.
  have denominator : 8*k%:R = 4*divisor by rewrite /divisor; ring.
  by rewrite denominator invfM /upper /mass; ring.
rewrite divide; apply: lt_le_trans (_ : upper/4 < upper) _; first by lra.
rewrite /upper -mulrA.
exact: (@ler_wpM2r R _ (ltW factor0) _ _ second_square).
Qed.

End DecayTiltCalibration.
