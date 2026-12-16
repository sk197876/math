(** OpenAI (2026), Lemma 7.2. One upper bound for all fitting scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

From OpenAI2026aer Require Import FitPairAnchor FailureRateLengths FailureRadialLengths.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureRateLimits.
Variables (R : realType) (m : nat) (k C0 B : R).
Local Notation delta := ((1:R)/4096).
Local Notation alpha := (delta/1024).

Variables (u u1 v0 v1 : R).
Local Notation h b := (C0* b).

(** Source for [aer_failure_rate_limits]: blueprint ce:failed,
    eq:ce:physicalparameters. Both sheet counts use the same
    smallness bound on the jet. The distance to the reference
    graph is small even at the inner endpoint. *)
Definition aer_failure_rate_limits (a : R) :=
  forall s ell, 0 < ell <= s -> s <= a ->
  [ /\ s <= 1, 2* ell <= 1, k*(70* ell) <= 1/6, m%:R*(C0* s)^+2 <= 1/32 &
    [ /\ 32* B*((delta/8)* ell)^+2 <= 1, C0* s <= 1/1024,
      C0* s <= v0, C0* s <= v1 &
      [ /\ ell <= u, ell <= u1 & forall b, 0 < b <= s ->
        [ /\ b <= u1, h b <= u* alpha, h b <= alpha, h b* ell <= delta* ell/8 &
          4* k*(h b* ell) <= 1 ] ] ] ].

(** Source for [aer_failure_rate_limits_make]: blueprint
    ce:failed, eq:ce:physicalparameters. *)
Theorem aer_failure_rate_limits_make :
    1 <= k -> 0 < C0 -> 0 < u -> 0 < u1 -> 0 < v0 -> 0 < v1 ->
    exists a, 0 < a /\ aer_failure_rate_limits a.
Proof.
move=> kp cp up u1p v0p v1p.
have [r [rp lengths]] := @aer_failure_rate_lengths R m k C0 B kp.
have /andP[ap a1] := @aer_failure_radial_fraction R.
pose p := Num.min (1/1024) (Num.min v0 (Num.min v1 (Num.min (u* alpha) alpha))).
have xp : 0 < (1:R)/1024 := divr_gt0 ltr01 (ltr0n R 1024).
have pp : 0 < p by rewrite /p !lt_min xp v0p v1p (mulr_gt0 up ap) ap.
have [d [dp low]] := @aer_fit_small_factor R C0 p pp.
pose a := Num.min r (Num.min u (Num.min u1 d)).
have pos : 0 < a by rewrite /a !lt_min rp up u1p dp.
exists a; split=> // s ell es.
rewrite /a !le_min=> /andP[sr /andP[su /andP[su1 sd]]].
have [one half chart tilt [mean small]] := lengths s ell es sr.
have /andP[ep se] := es.
have lh := low s (introT andP (conj (ltW (lt_le_trans ep se)) sd)).
rewrite /p !le_min in lh.
move/andP: lh=> [tiny /andP[first /andP[second /andP[third last]]]].
split=> //; split=> //; split; [exact (le_trans se su)|exact (le_trans se su1)|].
move=> b /andP[bp bs].
have hb := ler_wpM2l (ltW cp) bs.
have cap := le_trans hb last.
split; [exact (le_trans bs su1)|exact (le_trans hb third)|exact cap| |].
- have less : alpha <= delta/8.
    apply: (ler_wpM2l (divr_ge0 (ler01 : (0:R) <= 1) (ler0n R 4096))).
    by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  by rewrite [delta* ell/8]mulrAC; exact (ler_wpM2r (ltW ep) (le_trans cap less)).
exact (small _ (le_trans cap a1)).
Qed.
End FailureRateLimits.
