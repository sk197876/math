(** OpenAI (2026), Lemma 7.2. The order of the constants in the choice of chart *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureChartLimits.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


(** Source for [aer_failure_chart_limits]: blueprint ce:failed,
    eq:ce:physicalparameters. Take a single threshold for the
    first radius. It works for all the fitting radii. *)
Lemma aer_failure_chart_limits (r d k C : R) :
    0 < r -> 0 < d -> 1 <= k -> 0 < C ->
    exists u, 0 < u <= 1/100 /\
    forall s ell, 0 < ell <= s -> s <= u ->
      [ /\ 73* ell < d, 2* k* ell <= 1, C* s < r & C* s <= 1/1024 ].
Proof.
move=> rp dp k1 cp.
pose a := Num.min (1/1024) (r/2).
pose u := Num.min (1/100) (Num.min (d/100) (Num.min (1/(2* k)) (a/C))).
have kp := lt_le_trans ltr01 k1.
have ap : 0 < a.
  by rewrite /a lt_min div1r invr_gt0 ltr0n /= divr_gt0 ?ltr0n.
have first : 0 < (1:R)/100 by rewrite div1r invr_gt0 ltr0n.
have second : 0 < d/100 by rewrite divr_gt0 ?ltr0n.
have third : 0 < 1/(2*k) by rewrite div1r invr_gt0 mulr_gt0 ?ltr0n.
have fourth : 0 < a/C by rewrite divr_gt0.
have up : 0 < u by rewrite /u !lt_min first second third fourth.
have ul : u <= 1/100 by rewrite /u ge_min lexx.
exists u; split; first by rewrite up ul.
move=> s ell /andP[ep es]; rewrite /u !le_min=> /andP[_ /andP[ds /andP[ks sc]]].
have sd := le_trans es ds.
have sk := le_trans es ks.
have pos2 : 0 < 2*k by rewrite mulr_gt0 ?ltr0n.
rewrite ler_pdivlMr ?ltr0n // in sd.
rewrite ler_pdivlMr // in sk.
rewrite ler_pdivlMr // mulrC /a le_min in sc.
move/andP: sc=> [ca cr].
split=> //.
- have lt : 73*ell < ell*100 by rewrite mulrC ltr_pM2l // ltr_nat.
  exact (lt_le_trans lt sd).
- by rewrite mulrC.
have half : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
exact (le_lt_trans cr half).
Qed.
End FailureChartLimits.
