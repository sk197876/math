(** OpenAI (2026), Lemma 2.7. Exponents for the
    distribution estimate and its integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import DescentScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentExponent.
Variable R : realType.
Local Notation pow := (@real_power R).

(** Source for [aer_moment_exponent]: blueprint eq:lt:p-range.
    Choose beta strictly between 1/2-1/p and the smaller
    of 1/2 and 1/m. *)
Lemma aer_moment_exponent (m : nat) (p : R) :
  (0 < m)%N -> 2 < p -> m%:R*(1/2-1/p) < 1 ->
  exists beta : R, [ /\ 0 < beta, beta < 1/2, m%:R*beta < 1 & (1/2-beta) * p < 1 ].
Proof.
move=> mp p2 bound.
have m0 : 0 < (m%:R:R) by rewrite ltr0n.
have p0 : 0 < p := lt_trans (ltr0n R 2) p2.
pose e := 1/2-1/p.
have ep : 0 < e by rewrite /e subr_gt0 ltr_pdivrMr //; lra.
have eh : e < 1/2 by rewrite /e ltrBlDr ltrDl divr_gt0.
have em : e < 1/m%:R by rewrite ltr_pdivlMr // mulrC.
have lo : e < Num.min (1/2) (1/m%:R) by rewrite lt_min eh em.
pose beta := (e+Num.min (1/2) (1/m%:R))/2.
have high : e < beta by rewrite /beta ltr_pdivlMr ?ltr0n //; lra.
have low : beta < Num.min (1/2) (1/m%:R) by rewrite /beta ltr_pdivrMr ?ltr0n //; lra.
rewrite lt_min in low; have /andP[bh bm] := low.
exists beta; split=> //.
- exact (lt_trans ep high).
- by rewrite mulrC; rewrite ltr_pdivlMr // in bm.
rewrite -ltr_pdivlMr //.
by rewrite ltrBlDr addrC -ltrBlDr.
Qed.

(** Source for [aer_layer_ratio]: blueprint eq:lt:config-moment.
    The ratio of successive pth powers of the height levels. *)
Definition aer_layer_ratio (p beta : R) := pow (pow 2 (1/2-beta)) p.

(** Source for [aer_layer_ratio_lt]: blueprint eq:lt:p-range.
    The geometric series for the integral has ratio strictly
    less than one after multiplication by the mass ratio 1/2. *)
Lemma aer_layer_ratio_lt (p beta : R) :
  0 < p -> beta < 1/2 -> (1/2-beta) * p < 1 -> aer_layer_ratio p beta < 2.
Proof.
move=> pp bh small; have ep : 0 < 1/2-beta by rewrite subr_gt0.
have bp : 1 < (2:R) by rewrite ltr1n.
rewrite /aer_layer_ratio (real_power_positive_iterate (ler0n R 2) ep pp).
by have := aer_power_exponent_strict bp small; rewrite real_power_one_exponent ?ler0n.
Qed.

(** Source for [aer_power_of_natural_power]: blueprint
    eq:lt:config-moment. Take the real power of a geometric
    sequence. *)
Lemma aer_power_of_natural_power (x p : R) (n : nat) :
  0 <= x -> pow (x^+n) p = (pow x p)^+n.
Proof.
move=> xn; elim: n=> [|n ih]; first by rewrite !expr0 real_power_one_base.
by rewrite !exprS (real_power_product p xn (exprn_ge0 n xn)) ih.
Qed.

(** Source for [aer_level_power]: blueprint eq:lt:config-moment.
    At energy level 2^n d the two powers of d combine into
    its square root before taking the pth power. *)
Lemma aer_level_power (H s d p beta : R) n :
  0 <= H -> 0 < s -> 0 < d -> 0 < beta -> beta < 1/2 ->
  pow (H*(s*aer_level_height d (2^+n*d) beta)) p =
    pow (H*(s*Num.sqrt d)) p * (aer_layer_ratio p beta)^+n.
Proof.
move=> hn sp dp ep bh.
have two := ler0n R 2.
have first : aer_level_height d (2^+n*d) beta =
    Num.sqrt d * (pow 2 (1/2-beta))^+n.
  rewrite /aer_level_height (real_power_product _ (exprn_ge0 n two) (ltW dp))
    (aer_power_of_natural_power _ _ two) mulrA mulrAC.
  by rewrite -real_power_add_exponents_positive // addrC subrK real_power_positive_square_root.
rewrite first [s * (_ * _)]mulrA [H * (_ * _)]mulrA.
have good := mulr_ge0 hn (mulr_ge0 (ltW sp) (sqrtr_ge0 d)).
by rewrite (real_power_product _ good (exprn_ge0 n (real_power_nonnegative _ _)))
  aer_power_of_natural_power // real_power_nonnegative.
Qed.
(** Source for [aer_level_terminal]: blueprint eq:lt:config-moment.
    A finite dyadic multiple of a positive energy reaches
    the fixed stopping threshold. *)
Lemma aer_level_terminal (t d : R) :
  0 < d -> exists n, t <= 2^+n*d.
Proof.
move=> dp.
have [n hi] := geometric_powers_unbounded (t/d) (ltac:(by rewrite ltr1n) : 1 < (2:R)).
by exists n; rewrite ltr_pdivrMr // in hi; exact (ltW hi).
Qed.

(** Source for [aer_level_fraction]: blueprint eq:lt:config-moment.
    At the nth energy level the exceptional measure has the
    factor 2 to the power -n. *)
Lemma aer_level_fraction (d : R) n :
  0 < d -> [ /\ 0 < 2^+n*d, d <= 2^+n*d & d/(2^+n*d) = (2^+n)^-1 ].
Proof.
move=> dp; have tp : 1 < (2:R) by rewrite ltr1n.
split.
- exact (mulr_gt0 (exprn_gt0 n (ltr0n R 2)) dp).
- exact (ler_peMl (ltW dp) (exprn_ege1 n (ltW tp))).
by rewrite invfM mulrCA mulfV ?gt_eqF // mulr1.
Qed.
End DescentExponent.
