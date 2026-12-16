(** OpenAI (2026), Lemma 7.2. The common threshold on a prescribed family of disks. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import FailureCountGrowth FitPairAnchor.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureCountThreshold.
Variable R : realType.

(** Source for [aer_failure_count_threshold]: blueprint
    ce:failed and eq:ce:physicalparameters. Fix the test
    first. Choose a threshold for the slope which pays
    for both the horizontal and the projected errors. *)
Theorem aer_failure_count_threshold m Q (M c B L t : R) :
    0 < c -> 0 <= B -> 0 <= L -> 0 < t ->
    exists v e, [ /\ 0 < v, 0 <= e, 2* e*(1+Q%:R) <= 1/4 &
      forall D, 0 <= D <= v ->
      [ /\ D*(1+M) <= c/4, (1+D)^+m <= 1+e,
        0 <= B* D^+2 <= t & L*(B* D^+2) <= e* c ] ].
Proof.
move=> cp bn ln tp.
have [e [ep tiny]] := @aer_fit_small_factor R (2*(1+Q%:R)) (1/4) (ltac:(by lra)).
have [u1 [a1 first]] := @aer_fit_small_factor R (1+M) (c/4) (ltac:(by lra)).
have [u2 [a2 second]] := @aer_fit_small_factor R (2^+m) e ep.
have [u3 [a3 third]] := @aer_fit_small_factor R B t tp.
have [u4 [a4 last]] := @aer_fit_small_factor R (L* B) (e* c) (mulr_gt0 ep cp).
exists (Num.min 1 (Num.min u1 (Num.min u2 (Num.min u3 u4)))),e.
split.
- by rewrite !lt_min ltr01 a1 a2 a3 a4.
- exact (ltW ep).
- by rewrite mulrAC; apply: tiny; rewrite (ltW ep) lexx.
move=> D /andP[dn cap].
rewrite !le_min in cap.
move/andP: cap=> [d1 /andP[d2 /andP[d3 /andP[d4 d5]]]].
have sq := ler_piMl dn d1.
have d2d : D^+2 <= D by rewrite expr2.
have bound := mulr_ge0 bn (sqr_ge0 D).
split.
- by rewrite mulrC; apply: first; rewrite dn d2.
- apply: (le_trans (@aer_failure_count_growth R m D (introT andP (conj dn d1)))).
  by apply: lerD (lexx _) _; apply: second; rewrite dn d3.
- by rewrite bound /=; apply: third; rewrite sqr_ge0 (le_trans d2d d4).
by rewrite mulrA; apply: last; rewrite sqr_ge0 (le_trans d2d d5).
Qed.
End FailureCountThreshold.
