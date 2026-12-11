(** Giusti (2003), Theorem 2.13, p. 66.
    At the source's choice of the splitting threshold, the two
    coefficients share the same interpolated endpoint factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
From Federer Require Import RealPower RealPowerDivision RealPowerContinuity
  RealPowerSuccessor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Threshold.
Variable R : realType.

Definition giusti_2_13_threshold (s r Ks Kr : R) :=
  real_power (Ks/Kr) (r-s)^-1.

Lemma giusti_2_13_threshold_positive (s r Ks Kr : R) :
  0 < Ks -> 0 < Kr -> 0 < giusti_2_13_threshold s r Ks Kr.
Proof.
move=> hKs hKr; apply: real_power_strictly_positive; by rewrite divr_gt0.
Qed.

Lemma giusti_marcinkiewicz_exponents_sum (p s r : R) :
  s < r -> (p-s)/(r-s) + (r-p)/(r-s) = 1.
Proof.
move=> hsr.
rewrite -mulrDl (_ : p-s+(r-p) = r-s); last by ring.
by rewrite divff ?gt_eqF // subr_gt0.
Qed.

Lemma giusti_marcinkiewicz_power_one_minus (a e : R) :
  0 < a -> a / real_power a e = real_power a (1-e).
Proof.
move=> ha.
by rewrite real_power_add_exponents_positive // real_power_one_exponent ?ltW //
  real_power_negative_exponent.
Qed.

Theorem giusti_2_13_threshold_coefficients (s p r Ks Kr : R) :
  s < p -> p < r -> 0 < Ks -> 0 < Kr ->
  let gamma := giusti_2_13_threshold s r Ks Kr in
  let E := real_power Ks ((r-p)/(r-s)) * real_power Kr ((p-s)/(r-s)) in
  Ks / real_power gamma (p-s) = E /\ Kr / real_power gamma (p-r) = E.
Proof.
move=> hsp hpr hKs hKr gamma E.
have hsr := lt_trans hsp hpr.
have hDiff : 0 < r-s by rewrite subr_gt0.
have hg := @giusti_2_13_threshold_positive s r Ks Kr hKs hKr.
have hX : 0 <= Ks/Kr by rewrite divr_ge0 ?ltW.
have hSp : 0 < p-s by rewrite subr_gt0.
have hPr : 0 < r-p by rewrite subr_gt0.
have hp : real_power gamma (p-s) = real_power Ks ((p-s)/(r-s)) /
    real_power Kr ((p-s)/(r-s)).
  by rewrite /gamma /giusti_2_13_threshold real_power_positive_iterate ?invr_gt0 //
    [(r-s)^-1*(p-s)]mulrC real_power_division ?ltW.
have hr : real_power gamma (r-p) = real_power Ks ((r-p)/(r-s)) /
    real_power Kr ((r-p)/(r-s)).
  by rewrite /gamma /giusti_2_13_threshold real_power_positive_iterate ?invr_gt0 //
    [(r-s)^-1*(r-p)]mulrC real_power_division ?ltW.
have hsum := @giusti_marcinkiewicz_exponents_sum p s r hsr.
have e1 : 1-(p-s)/(r-s) = (r-p)/(r-s) by rewrite -{1}hsum [(p-s)/(r-s)+(r-p)/(r-s)]addrC addrK.
have e2 : 1-(r-p)/(r-s) = (p-s)/(r-s) by rewrite -{1}hsum addrK.
split.
- rewrite hp /E invfM invrK.
  rewrite mulrA.
  by rewrite giusti_marcinkiewicz_power_one_minus // e1.
rewrite -opprB real_power_negative_exponent // invrK hr /E.
rewrite mulrA [Kr * real_power _ _]mulrC -mulrA.
by rewrite giusti_marcinkiewicz_power_one_minus // e2.
Qed.

Theorem giusti_2_13_balanced_constant (s p r Ks Kr : R) :
  s < p -> p < r -> 0 < Ks -> 0 < Kr ->
  let gamma := giusti_2_13_threshold s r Ks Kr in
  p*(Ks*((p-s)^-1 / real_power gamma (p-s)) +
     Kr*((r-p)^-1 / real_power gamma (p-r))) =
  p*((p-s)^-1 + (r-p)^-1)*
    (real_power Ks ((r-p)/(r-s)) * real_power Kr ((p-s)/(r-s))).
Proof.
move=> hsp hpr hKs hKr gamma.
have [hS hR] := @giusti_2_13_threshold_coefficients s p r Ks Kr hsp hpr hKs hKr.
rewrite /gamma [Ks*_]mulrCA [Kr*_]mulrCA hS hR.
ring.
Qed.
End Threshold.
