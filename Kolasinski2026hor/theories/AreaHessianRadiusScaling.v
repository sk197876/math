(** MK2, Lemma 7.6. Collect the radius powers in the
    affine-error estimate and the cutoff Morrey estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra ring.
From Federer Require Import RealPower RealPowerSuccessor
  RealPowerHalfNatural RealPowerContinuity RealPowerNaturalHausdorff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HessianRadiusScaling.
Variable R : realType.
Local Notation P := (@real_power R).

Lemma mk2_7_6_menne_radius_scaling (r Gamma C B L1 F2 W : R) (m : nat) :
  0 < r -> 0 <= Gamma -> 0 <= C -> 0 <= B ->
  W <= Gamma*P r (-2-m%:R+1/2)*L1 ->
  L1 <= C*r*(B*P r (m%:R/2)*F2) ->
  W <= (Gamma*C*B)*P r (-1/2-m%:R/2)*F2.
Proof.
move=> hr hGamma hC hB hW hL.
apply: le_trans hW _.
apply: le_trans (ler_wpM2l (mulr_ge0 hGamma (real_power_nonnegative _ _)) hL) _.
have er : P r 1=r := @real_power_one_exponent R r (ltW hr).
have e : (Gamma*P r (-2-m%:R+1/2))*(C*r*(B*P r (m%:R/2)*F2)) =
    (Gamma*C*B)*(P r (-2-m%:R+1/2)*r*P r (m%:R/2))*F2 by ring.
rewrite e -{2}er -!real_power_add_exponents_positive //.
have eP : (-2-m%:R+1/2+1+m%:R/2 : R) = -1/2-m%:R/2 by field.
by rewrite eP.
Qed.

Lemma mk2_7_6_morrey_radius_scaling (r A f : R) (m : nat) :
  0 < r -> ((A*P r (-1/2-m%:R/2)*f)*P r (1/2)) = A*P r (-m%:R/2)*f.
Proof.
move=> hr.
have he : A*P r (-1/2-m%:R/2)*f*P r (1/2) =
    A*(P r (-1/2-m%:R/2)*P r (1/2))*f by ring.
rewrite he -real_power_add_exponents_positive //.
have e : (-1/2-m%:R/2+1/2 : R)= -m%:R/2 by field.
by rewrite e.
Qed.

Lemma mk2_7_6_ball_sqrt_scaling (r omega : R) m :
  0 < r -> 0 < omega -> Num.sqrt (omega*r^+m)=Num.sqrt omega*P r (m%:R/2).
Proof.
move=> hr ho.
have hSq : ((Num.sqrt r)^+m)^+2 = r^+m by rewrite exprAC sqr_sqrtr ?ltW.
have hRoot : Num.sqrt (r^+m) = (Num.sqrt r)^+m.
  by rewrite -{1}hSq sqrtr_sqr ger0_norm ?exprn_ge0 ?sqrtr_ge0.
by rewrite (sqrtrM _ (ltW ho)) hRoot real_power_half_natural.
Qed.

Lemma mk2_7_6_inverse_ball_weight (r y : R) m :
  0 < r -> P r (-m%:R/2)*(P r (m%:R/2)*y)=y.
Proof.
move=> hr; rewrite mulrA -real_power_add_exponents_positive //.
have e : (-m%:R/2+m%:R/2 : R) = 0 by ring.
by rewrite e real_power_zero_exponent mul1r.
Qed.
End HessianRadiusScaling.
