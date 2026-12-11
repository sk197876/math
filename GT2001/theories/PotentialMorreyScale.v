(** Gilbarg and Trudinger (2001), Theorem 7.17, pp. 163–164.
    The order-one potential bound has the radius exponent 1 - n/p. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealPower RealPowerNaturalHausdorff ConjugateExponents
  EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section PotentialMorreyScale.
Variables (R : realType) (n : nat) (p : R).
Local Notation q := (finite_conjugate_exponent p).
Local Notation gamma := (1-n%:R/p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation omega := (@euclidean_unit_ball_volume R n).

Lemma gt_7_17_kernel_exponent : (0 < n)%N -> n%:R < p ->
  1 < q /\ 0 < gamma /\ eta = q*gamma /\ (n%:R-1)*q < n%:R.
Proof.
move=> hn hp.
have hn1 : (1 : R) <= n%:R by rewrite ler1n.
have hp1 := le_lt_trans hn1 hp.
have hp0 := lt_trans (ltr01 : (0:R)<1) hp1.
have hq : 1 < q := finite_conjugate_exponent_strict hp1.
have hg : 0 < gamma by rewrite subr_gt0 ltr_pdivrMr // mul1r.
have hQ := finite_conjugate_exponent_product hp1.
have hId : eta = q*gamma.
  have hInv : q * p^-1 = q-1.
    have hProd : p * (q-1) = q by nra.
    have h := congr1 (fun t : R => t * p^-1) hProd.
    change ((p * (q-1)) * p^-1 = q * p^-1) in h.
    by rewrite mulrAC mulfV ?gt_eqF // mul1r in h; symmetry.
  have he : q*(n%:R/p) = n%:R*(q * p^-1) by ring.
  rewrite mulrBr he hInv; by ring.
have hEta : 0 < eta by rewrite hId mulr_gt0 //; exact: lt_trans ltr01 hq.
split=> //; split=> //; split=> //.
by nra.
Qed.

Theorem gt_7_17_ball_kernel_scale (r : R) :
  (0 < n)%N -> n%:R < p -> 0 < r ->
  real_power ((n%:R*omega) *
    (eta^-1 * real_power ((omega*r^+n)/omega) (eta/n%:R))) q^-1 =
  real_power ((n%:R*omega)*eta^-1) q^-1 * real_power r gamma.
Proof.
move=> hn hp hr.
have [hq [hg [hEta _]]] := gt_7_17_kernel_exponent hn hp.
have hq0 : 0 < q := lt_trans ltr01 hq.
have hqI : 0 < q^-1 by rewrite invr_gt0.
have hn0 : (0 : R) < n%:R by rewrite ltr0n.
have hE0 : 0 < eta by rewrite hEta mulr_gt0.
have homega := (euclidean_unit_ball_volumeE R n).2.
have he : (omega*r^+n)/omega = r^+n.
  by rewrite mulrAC divff ?gt_eqF // mul1r.
have hR : real_power (r^+n) (eta/n%:R) = real_power r eta.
  rewrite -(@real_power_natural_exponent R r n (ltW hr))
    (@real_power_positive_iterate R r n%:R (eta/n%:R) (ltW hr) hn0).
  - by rewrite mulrCA divff ?gt_eqF // mulr1.
  by rewrite divr_gt0.
have hExp : eta * q^-1 = gamma.
  by rewrite hEta (mulrAC q gamma q^-1) divff ?gt_eqF // mul1r.
rewrite he hR mulrA real_power_product; last exact: real_power_nonnegative.
  rewrite (@real_power_positive_iterate R r eta q^-1 (ltW hr) hE0 hqI).
  by rewrite hExp.
by rewrite !mulr_ge0 ?invr_ge0 ?ltW.
Qed.
End PotentialMorreyScale.
