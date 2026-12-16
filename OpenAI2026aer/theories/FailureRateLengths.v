(** OpenAI (2026), Lemma 7.2. The geometric smallness conditions for the two radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

From OpenAI2026aer Require Import FitPairAnchor FitSmallSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureRateLengths.
Variables (R : realType) (m : nat) (k C0 B : R).
Local Notation delta := ((1:R)/4096).
Local Notation alpha := (delta/1024).

(** Source for [aer_failure_rate_lengths]: blueprint ce:failed,
    eq:ce:physicalparameters. The curvature term in the mean
    value estimate carries the square of the fitting radius.
    The tilt of the reference graph is quadratic in its slope. *)
Lemma aer_failure_rate_lengths :
    1 <= k ->
    exists v, 0 < v /\ forall s ell, 0 < ell <= s -> s <= v ->
    [ /\ s <= 1, 2* ell <= 1, k*(70* ell) <= 1/6,
      m%:R*(C0* s)^+2 <= 1/32 &
      32* B*((delta/8)* ell)^+2 <= 1 /\
      forall h, h <= 1 -> 4* k*(h* ell) <= 1 ].
Proof.
move=> kp.
have half : 0 < (1:R)/2 by rewrite divr_gt0 ?ltr0n.
have sixth : 0 < (1:R)/6 by rewrite divr_gt0 ?ltr0n.
have small : 0 < (1:R)/32 by rewrite divr_gt0 ?ltr0n.
have [r [rp ar]] := @aer_fit_small_factor R (k*70) (1/6) sixth.
have [a [ap aa]] := @aer_fit_small_square R (m%:R* C0^+2) (1/32) small.
have [b [bp ab]] := @aer_fit_small_square R (32* B*(delta/8)^+2) 1 ltr01.
have [c [cp ac]] := @aer_fit_small_factor R (4* k) 1 ltr01.
pose v := Num.min (1/2) (Num.min r (Num.min a (Num.min b c))).
have vp : 0 < v by rewrite /v !lt_min half rp ap bp cp.
exists v; split=> // s ell /andP[ep es].
rewrite /v !le_min=> /andP[sh /andP[sr /andP[sa /andP[sb sc]]]].
have sp := lt_le_trans ep es.
have one : s <= 1 by lra.
have en := ltW ep.
split=> //.
- by lra.
- rewrite mulrA; apply: ar; by rewrite en (le_trans es sr).
- rewrite exprMn mulrA; apply: aa; by rewrite ?(ltW sp) ?one.
split.
- rewrite exprMn mulrA; apply: ab; [by rewrite en (le_trans es one)|exact (le_trans es sb)].
move=> h h1.
have kn := mulr_ge0 (ler0n R 4) (le_trans ler01 kp).
apply: (le_trans (ler_wpM2l kn (ler_piMl en h1))).
by apply: ac; rewrite en (le_trans es sc).
Qed.
End FailureRateLengths.
