(** OpenAI (2026), Lemma 7.2. The fixed interval of relative radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureRadialLengths.
Variable R : realType.
(** Source for [aer_failure_relative_radii]: blueprint
    eq:ce:limitfrequency. Compare the support of a radial
    test with the chart disk used in the signed estimate. *)
Lemma aer_failure_relative_radii (d h ell r : R) :
    0 < d <= 1/512 -> 0 < h <= 1 -> 0 < ell -> h*ell <= r <= 8*d*ell ->
    [ /\ 0 < r, 2*r <= ell/32, 0 < h <= 1 & 16*h*(ell/32) <= r ].
Proof.
move=> /andP[_ top] hh ep /andP[lo hi].
have hp := (andP hh).1.
split=> //.
- exact (lt_le_trans (mulr_gt0 hp ep) lo).
- have dx := ler_wpM2r (ltW ep) top.
  rewrite -mulrA in hi; by lra.
apply: (le_trans _ lo).
rewrite [16*h]mulrC -mulrA (ler_pM2l hp).
by lra.
Qed.

Local Notation delta := ((1:R)/4096).

(** Source for [aer_failure_radial_fraction]: blueprint
    eq:ce:limitfrequency. The lower endpoint is positive
    and independent of the fitting radius. *)
Lemma aer_failure_radial_fraction : 0 < delta/1024 <= 1.
Proof.
have dp : 0 < delta by rewrite divr_gt0 ?ltr0n ?ltr01.
have d1 : delta <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
rewrite ler_pdivrMr ?ltr0n // [leRHS]mul1r; exact (le_trans d1 (ler1n R 1024)).
Qed.

(** Source for [aer_failure_radial_lengths]: blueprint
    eq:ce:limitfrequency. The same multiplier normalises
    the radial tests at both endpoints. *)
Lemma aer_failure_radial_lengths ell r :
    0 < ell -> delta/1024*ell <= r <= 8*delta*ell ->
    [ /\ 0 < r, 2*r <= ell/32, 0 < delta/1024 <= 1 & 16*(delta/1024)*(ell/32) <= r ].
Proof.
have dd : 0 < delta <= 1/512.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n ?ltr01.
  by rewrite !div1r lef_pV2 ?posrE ?ltr0n // ler_nat.
exact (aer_failure_relative_radii dd aer_failure_radial_fraction).
Qed.

(** Source for [aer_failure_radial_cancel]: blueprint
    eq:ce:limitsign. Restore the factor r squared used
    in the definition of the mass excess. *)
Lemma aer_failure_radial_cancel (a r F D C L e : R) :
    0 < a -> 0 < r -> 2*(a/r^+2* F) <= a/r^+2* D+C*(a/r^+2* L)+e ->
    2* F <= D+C* L+(r^+2/a)* e.
Proof.
move=> ap rp high.
have sq := exprn_gt0 2 rp.
have one : a/r^+2*(r^+2/a) = 1.
  by rewrite mulrA divfK ?gt_eqF // divff ?gt_eqF.
rewrite -(ler_pM2l (divr_gt0 ap sq)) !mulrDr [a/_ * (r^+2/a*_)]mulrA one mul1r.
by rewrite [a/_ * (2*_)]mulrCA [a/_ * (C*_)]mulrCA.
Qed.
End FailureRadialLengths.
