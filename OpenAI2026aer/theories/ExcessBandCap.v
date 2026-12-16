(** OpenAI (2026), Lemma 5.5. The price on each band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth BandRoom BandFloor BandSpacing BandChoice
  ExcessBarrier ExcessMerger ExcessMergeRate GridLevels.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessBandCap.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).




Variables (Q : nat) (T H : R) (N : nat) (B : nat -> R).
Local Notation pow := (@real_power R).
Local Notation x := (F Q.+1 T).
Local Notation a0 := (x^+2).
Local Notation h := (fun i => 4^+i*H).
Local Notation y := (fun i => if i is j.+1 then 2*B j else a0).

(** Source for [aer_excess_band_cap]: blueprint eq:ex:band-spacing.
    Charge all preceding mergers before entering a band.
    At multiplicity one there is only one price. *)
Definition aer_excess_band_cap (i : nat) :=
  if (0 < Q)%N then E (h i*b Q (y i)) else x^+N.
Local Notation cap := aer_excess_band_cap.

Variables eps C d : R.
Hypotheses (ep : 0 < eps) (hp : 0 <= H) (cn : 0 <= C) (dn : 0 <= d)
  (wide : 3*C+2*d <= H) (ap : 0 < a0)
  (ln : 1 <= L a0) (high : X (Q * 2)%N 0 <= (L a0)^+3)
  (bands : @aer_band_spacing R Q T (h Q) (eps/2) B)
  (single : Q.+1 = 1%N -> x^+N <= pow (B 0%N) eps).

(** Source for [aer_excess_band_allowance]: blueprint eq:ex:band-spacing.
    Every reciprocal coefficient falls below the flux
    price on the band used at that stage. *)
Theorem aer_excess_band_allowance i :
    (i <= Q)%N -> cap i <= pow (B i) eps.
Proof.
move=> iq; rewrite /aer_excess_band_cap.
case: (ltnP 0 Q)=> qp.
- have [start _ _ levels room] := bands.
  have [_ apply0] := room qp.
  have lo : 0 <= h i := mulr_ge0 (exprn_ge0 _ (ler0n R 4)) hp.
  have up : h i <= h Q := ler_wpM2r hp (ler_weXn2l (ler1n R 4) iq).
  have [first later] := apply0 _ lo up.
  have bp := (levels i iq).1.
  have bn : 1 <= B i.
    have hi : 1 <= a0.
      have this := real_exponential_tangent laws (L a0).
      by rewrite (real_exponential_logarithm laws ap) in this; move: ln; lra.
    by have := @aer_grid_level_order R B Q levels 0%N i (leq0n _) iq; lra.
  have raise : pow (B i) (eps/2) <= pow (B i) eps.
    have pn : 0 <= L (B i) by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
    rewrite !(real_power_positive_base _ bp) real_exponential_order.
    by apply: ler_wpM2r=> //; move: ep; lra.
  apply: (le_trans _ raise).
  clear lo up bp bn raise.
  by case: i iq first later=> [|i] // iq first later; exact (later i iq).
have same : Q = 0%N by apply/eqP; rewrite -leqn0.
have zero : i = 0%N by apply/eqP; rewrite -leqn0; exact (leq_trans iq qp).
by rewrite zero; apply: single; rewrite same.
Qed.

(** Source for [aer_excess_band_merger]: blueprint eq:ex:merge-k
    and eq:ex:band-spacing. The argument a is the level at
    which the old stage ends. *)
Theorem aer_excess_band_merger i a u :
    (i < Q)%N -> a0 <= a <= 2*B i -> 0 <= u <= cap i ->
    @aer_excess_merge_coefficient R u (E (d*b Q a)) C <= cap i.+1.
Proof.
move=> iq /andP[low up] /andP[un cap0].
have qp := leq_trans (ltn0Sn i) iq.
rewrite /aer_excess_band_cap qp in cap0 *.
have [first _ _ levels _] := bands.
have i0 := leq_trans (leqnSn i) iq.
have ci := @aer_grid_level_order R B Q levels 0%N i (leq0n _) i0.
have y0 : a0 <= y i <= 2*B i.
  have positive := ap.
  clear up cap0; case: i iq i0 ci=> [|j] ij jj ci.
  - change (is_true (a0 <= a0 <= 2*B 0%N)).
    by apply/andP; split; lra.
  change (is_true (a0 <= 2*B j <= 2*B j.+1)).
  have inc := @aer_grid_level_order R B Q levels j j.+1 (leqnSn _) jj.
  have start := @aer_grid_level_order R B Q levels 0%N j (leq0n _)
    (leq_trans (leqnSn _) jj).
  by apply/andP; split; lra.
have step := @aer_excess_scale_order R Q a0 ap ln high.
have [_ left] := step _ _ (andP y0).1 (andP y0).2.
have [one right] := step _ _ low up.
have hi : H <= h i := ler_peMl hp (exprn_ege1 i (ler1n R 4)).
have hn := le_trans hp hi.
rewrite [4^+i.+1]exprS -[4*4^+i*H]mulrA.
apply: (@aer_excess_merge_rate R C d (b Q (2*B i)) (h i) u (E (d*b Q a))
  cn dn (le_trans one right) (le_trans wide hi)).
- rewrite un /=; apply: (le_trans cap0).
  by rewrite real_exponential_order; exact (ler_wpM2l hn left).
rewrite (ltW (real_exponential_positive laws _)) /= real_exponential_order.
exact (ler_wpM2l dn right).
Qed.
End ExcessBandCap.
