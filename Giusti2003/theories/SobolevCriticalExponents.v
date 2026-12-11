(** Giusti (2003), Theorem 3.7, p. 92, equation (3.14).
    The choice of power in the application of the p=1 estimate
    makes both exponents of the function equal to p*. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals ring.
From Federer Require Import RealPower RealPowerSuccessor ConjugateExponents.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Lemma giusti_3_7_critical_exponents (R : realType) (n : nat) (p : R) : 1 < p -> p < n%:R ->
  let r := (n%:R : R) * (p-1) / (n%:R - p) in
  let pstar := (n%:R : R) * p / (n%:R - p) in
  0 < r /\ r * finite_conjugate_exponent p = pstar /\
  (r+1) * (n%:R / (n%:R - 1)) = pstar.
Proof.
move=> hp hn r pstar.
have hnp : 0 < n%:R - p by rewrite subr_gt0.
have hp1 : 0 < p-1 by rewrite subr_gt0.
have hn1 : 0 < (n%:R : R)-1 by rewrite subr_gt0; exact: lt_trans hp hn.
have hn0 : 0 < (n%:R : R) := lt_trans (lt_trans ltr01 hp) hn.
split; first by rewrite /r divr_gt0 ?mulr_gt0.
split.
- rewrite /r /pstar /finite_conjugate_exponent.
  field; by rewrite ?gt_eqF.
rewrite /r /pstar.
field; by rewrite ?gt_eqF.
Qed.

Lemma giusti_3_7_cancel_critical_power (R : realType) (b g C r : R) :
  0 <= b -> 0 <= g -> 0 <= C -> 0 < r ->
  real_power b (r+1) <= C*(r+1)*real_power b r*g -> b <= C*(r+1)*g.
Proof.
move=> hb hg hC hr hB.
have hr1 : 0 <= r+1 := addr_ge0 (ltW hr) ler01.
case: (lerP b 0)=> hb0.
- have e0 : b=0 by apply/eqP; rewrite eq_le hb0 hb.
  by rewrite e0 mulr_ge0 ?mulr_ge0.
have hPos : 0 < real_power b r by apply: real_power_strictly_positive.
rewrite (@real_power_add_exponents_positive R b r 1 hb0)
  (@real_power_one_exponent R b (ltW hb0)) in hB.
have e : C*(r+1)*real_power b r*g = real_power b r*(C*(r+1)*g) by ring.
by rewrite e (ler_pM2l hPos) in hB.
Qed.
