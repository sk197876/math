(** OpenAI (2026), Lemma 7.2. The endpoint radii and the two parameter cells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

From OpenAI2026aer Require Import FailureRadialLengths.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureRateRadii.
Variable R : realType.

(** Source for [aer_failure_rate_interval]: blueprint
    eq:ce:limitfrequency. Compare the two endpoints before
    fixing the fraction of the fitting radius. *)
Lemma aer_failure_rate_interval (d ell : R) :
    0 < d <= 1/2 -> 0 < ell ->
    [ /\ 0 < d/1024* ell <= 8* d* ell,
      8* d* ell <= (8*1024)*(d/1024* ell),
      2*(d/1024* ell) < d* ell/384 & d* ell/384 <= ell/8 ].
Proof.
move=> /andP[dp d1] ep.
have pos := mulr_gt0 dp ep.
have small := ler_wpM2r (ltW ep) d1.
rewrite [d/1024* ell]mulrAC -[8* d* ell]mulrA.
have clear0 (x : R) : 8*1024*(x/1024) = 8* x.
  by rewrite -mulrA [1024*_]mulrC divfK ?gt_eqF ?ltr0n.
rewrite clear0; split.
- apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  apply: le_trans _ (ler_peMl (ltW pos) (ler1n R 8)).
  rewrite ler_pdivrMr ?ltr0n //; exact (ler_peMr (ltW pos) (ler1n R 1024)).
- exact: le_refl.
- pose x := d*ell.
  change (is_true (2*(x/1024) < x/384)).
  rewrite mulrA ltr_pdivrMr ?ltr0n // [x/384*1024]mulrAC ltr_pdivlMr ?ltr0n //.
  by rewrite [2*x*384]mulrAC [x*1024]mulrC (ltr_pM2r pos) -natrM ltr_nat.
apply: (le_trans (ler_wpM2r _ small)); first by rewrite invr_ge0 ler0n.
by lra.
Qed.

Local Notation delta := ((1:R)/4096).
Local Notation a := (delta/1024).
Local Notation b := (8* delta).

(** Source for [aer_failure_rate_radii]: blueprint ce:failed,
    eq:ce:limitfrequency. Both endpoints lie in the range of
    the signed tests, including their boundaries. *)
Lemma aer_failure_rate_radii ell :
    0 < ell ->
    [ /\ 0 < a* ell <= b* ell, b* ell <= (8*1024)*(a* ell),
      2*(a* ell) < delta* ell/384, delta* ell/384 <= ell/8 &
      forall r, a* ell <= r <= b* ell ->
        [ /\ 0 < r <= ell/2, 2* r <= ell/32 & 2* r < ell/8 ] ].
Proof.
move=> ep.
have dd : 0 < delta <= 1/2.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n ?ltr01.
  by rewrite !div1r lef_pV2 ?posrE ?ltr0n // ler_nat.
have [first second third fourth] := aer_failure_rate_interval dd ep.
split=> // r rr.
have [rp big _ _] := aer_failure_radial_lengths ep rr.
have half (x : R) : 2* x <= ell/32 -> x <= ell/2 /\ 2* x < ell/8.
  by move=> high; split; lra.
have [low high] := half _ big.
by split=> //; apply/andP.
Qed.

(** Source for [aer_failure_rate_ratio]: blueprint
    eq:ce:limitfrequency. The ratio is fixed throughout the
    iteration of the frequency bound. *)
Lemma aer_failure_rate_ratio : (1:R) <= 8*1024.
Proof.
exact (le_trans (ler1n R 8) (ler_peMr (ler0n R 8) (ler1n R 1024))).
Qed.
End FailureRateRadii.
