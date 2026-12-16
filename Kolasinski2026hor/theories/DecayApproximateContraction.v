(** Kolasiński, Lemma 10.7. For the contraction chosen in the
    statement, the exponent in the decay estimate of 10.3 is k+2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealPower RealPowerContinuity RealPowerNaturalHausdorff RealPowerLogarithm
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From MK2 Require Import DecayIteration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayApproximateContraction.
Variable R : realType.
Local Notation log := (@RealExponential.logarithm R).

Definition mk2_10_7_decay_contraction k : R := ((2:R)^+(20 * k.+2)%N)^-1.

Theorem mk2_10_7_decay_contraction_exponent k :
  let contraction := mk2_10_7_decay_contraction k in
  0 < contraction < 1 /\
  contraction=real_power 2 (-((20 * k.+2)%N%:R:R)) /\
  mk2_10_3_decay_exponent contraction=(k.+2%:R:R).
Proof.
pose m := (20 * k.+2)%N.
pose p := (2:R)^+m.
have two0 : 0 < (2:R) := ltr0n R 2.
have m0 : (0 < m)%N by rewrite /m muln_gt0.
have p0 : 0 < p by rewrite /p exprn_gt0.
have p1 : 1 < p.
  by rewrite /p -[ltLHS](expr0 (2:R)) ltr_eXn2l ?ltr1n.
change (0 < p^-1 < 1 /\ p^-1=real_power 2 (-(m%:R:R)) /\
  mk2_10_3_decay_exponent p^-1=(k.+2%:R:R)).
split.
- rewrite invr_gt0 p0 -[ltRHS]invr1 (@ltf_pV2 R _ _ p0 ltr01).
  exact p1.
split.
- by rewrite (@real_power_negative_exponent R 2 _ two0)
    (@real_power_natural_exponent R 2 m (ltW two0)).
have log2 : 0 < log 2.
  by rewrite -(@real_logarithm_one R) ltNge real_logarithm_order ?ltr01 ?two0 // -ltNge ltr1n.
have log_power : log p=m%:R*log 2.
  by rewrite /p -(@real_power_natural_exponent R 2 m (ltW two0)) real_logarithm_power.
rewrite /mk2_10_3_decay_exponent invrK log_power /m natrM.
have denom0 : 0 < 20*log 2 := mulr_gt0 (ltr0n R 20) log2.
have regroup : (20:R)*k.+2%:R*log 2=k.+2%:R*(20*log 2) by ring.
by rewrite regroup -mulrA mulfV ?mulr1 ?gt_eqF.
Qed.

End DecayApproximateContraction.
