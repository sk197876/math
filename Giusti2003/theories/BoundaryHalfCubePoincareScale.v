(** Giusti (2003), Proposition 10.2, p. 359. The Poincaré
    factor in the volume term on a half-cube is proportional
    to its radius, with a dimensional constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
From Federer Require Import RealPower RealPowerNaturalHausdorff EuclideanBallVolume.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryHalfCubePoincareScale.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation a := (@euclidean_unit_ball_volume R m).
Local Notation power := ((m%:R : R)^-1).

Theorem giusti_10_33_half_cube_poincare_scale :
  exists C : R, 0 < C /\ forall r : R, 0 < r ->
    real_power ((r*(2*r)^+n)/a) power = C*r.
Proof.
have hm : 0 < (m%:R : R) by rewrite ltr0n.
have ha : 0 < a := (euclidean_unit_ball_volumeE R m).2.
have h2 : 0 < (2:R)^+n/a by rewrite divr_gt0 ?exprn_gt0 ?ltr0n.
exists (real_power ((2:R)^+n/a) power); split; first exact: real_power_strictly_positive h2.
move=> r hr.
have e : (r*(2*r)^+n)/a = ((2:R)^+n/a)*r^+m.
  rewrite exprMn exprS.
  ring.
have hr0 : 0 <= r^+m by rewrite exprn_ge0 ?ltW.
rewrite e (real_power_product _ (ltW h2) hr0).
rewrite -(real_power_natural_exponent n.+1 (ltW hr)).
exact: (congr1 (fun t => real_power ((2:R)^+n/a) power*t) (real_power_root_cancel (ltW hr) hm)).
Qed.
End BoundaryHalfCubePoincareScale.
