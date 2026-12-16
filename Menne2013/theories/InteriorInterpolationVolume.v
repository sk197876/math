(** Menne (2013), Lemma 3.6, p. 725. Express the
    Poincare coefficient with the printed powers of the radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import EuclideanBallVolume RealPower RealPowerSuccessor
  RealPowerNaturalHausdorff ConjugateExponents.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section InteriorInterpolationVolume.
Variables (R : realType) (m : nat) (p : R).
Local Notation q := (finite_conjugate_exponent p).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation alpha := ((m%:R+1)-m%:R/p).
Local Notation A := ((1+(2:R)^+m)*(2:R)^+m*real_power omega q^-1).
Local Notation B := (4*(2:R)^+m).

Lemma menne_3_6_interpolation_volume_scale (r : R) :
  (0 < m)%N -> 1 < p -> 0 < r ->
  (1+(2:R)^+m)*((2:R)^+m*r*real_power (omega*r^+m) q^-1)=A*real_power r alpha /\
  (2:R)^+m*(r/4)^-1=B/r.
Proof.
move=> hm hp hr.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hp1 : 0 < p-1 by rewrite subr_gt0.
have hq : 0 < q^-1 by rewrite invr_gt0 /finite_conjugate_exponent divr_gt0.
have hm0 : (0:R) < m%:R by rewrite ltr0n.
have eqInv : q^-1 = 1-p^-1.
  by rewrite /finite_conjugate_exponent invfM invrK mulrBr mulr1 mulVf ?gt_eqF.
have eqExp : (m%:R : R)*q^-1+1=alpha by rewrite eqInv; ring.
split.
- rewrite (@real_power_product R omega (r^+m) q^-1
    (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr))).
  rewrite -(@real_power_natural_exponent R r m (ltW hr)).
  rewrite (@real_power_positive_iterate R r m%:R q^-1 (ltW hr) hm0 hq).
  rewrite -eqExp (@real_power_add_exponents_positive R r _ _ hr)
    (real_power_one_exponent (ltW hr)).
  ring.
rewrite invfM invrK; ring.
Qed.
End InteriorInterpolationVolume.
