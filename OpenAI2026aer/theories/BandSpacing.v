(** OpenAI (2026), Lemma 5.5. Choice of successive bands in
    the proof of the outward envelope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth BandRoom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section BandSpacing.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).


(** Source for [aer_band_level]: blueprint ex:new-band-spacing.
    Here j is two less than the number of logarithms in the current
    rate. Level zero precedes the first band. *)
Definition aer_band_level j (z : R) i := X j.+2 (8^+i * z).
Local Notation B := aer_band_level.

(** Source for [aer_band_argument]: blueprint ex:new-band-spacing.
    Successive arguments increase by a factor of eight. *)
Lemma aer_band_argument (z : R) i : 0 <= z -> z <= 8^+i*z.
Proof.
move=> zp.
have low := ler_wpM2r zp (exprn_ege1 i (ltac:(by lra) : (1:R) <= 8)).
by rewrite mul1r in low.
Qed.

(** Source for [aer_band_successor]: blueprint ex:new-band-spacing.
    The estimate of order three at the bottom is valid at each step. *)
Lemma aer_band_successor j (z : R) i :
  402 <= z ->
  [ /\ 402 <= B j z i, 4*(B j z i)^+2 < B j z i.+1 &
      2*(B j z i)^+3 <= real_power (B j z i.+1) (1/10) ].
Proof.
move=> hi.
have lo := le_trans hi (@aer_band_argument z i (ltac:(by lra))).
rewrite /aer_band_level (exprS (8:R) i) -[8 * 8^+i * z]mulrA.
have [first _ last] := @aer_band_square R j _ _ lo (lexx _).
by split=> //; exact (le_trans lo (aer_iterated_exp_lower _ _)).
Qed.

(** Source for [aer_band_next_factor]: blueprint eq:ex:iterated-spacing.
    The constants for both S_1 and S_h may be taken below the
    same bound on the exponent of exp(b). *)
Lemma aer_band_next_factor Q (z c eps y : R) i :
  (0 < Q)%N -> 402 <= z -> 0 <= c -> c <= z ->
  0 < eps -> eps^-1 <= z ->
  B (Q * 2)%N z i <= y -> y <= (B (Q * 2)%N z i)^+2 ->
  E (c*b Q y) <= real_power (B (Q * 2)%N z i.+1) eps.
Proof.
move=> qp hi cp cz ep ez lo upper.
have step := @aer_band_argument z i (ltac:(by lra)).
rewrite /aer_band_level (exprS (8:R) i) -[8 * 8^+i * z]mulrA.
exact (@aer_band_factor R Q _ _ c eps y qp (le_trans hi step) (lexx _)
  cp (le_trans cz step) ep (le_trans ez step) lo upper).
Qed.

(** Source for [aer_band_top]: blueprint ex:new-band-spacing.
    There are Q+1 bands when the lower induction ends at Q. *)
Lemma aer_band_top j (z : R) Q :
  402 <= z -> 8^+Q.+2 <= z -> 2*B j z Q.+1 < X j.+2 (z^+2)/2.
Proof.
move=> hi enough.
have lo := le_trans hi (@aer_band_argument z Q.+1 (ltac:(by lra))).
have step : 8*(8^+Q.+1 * z) <= z^+2.
  rewrite mulrA -exprS expr2.
  exact (ler_wpM2r (ltac:(by lra) : 0 <= z) enough).
have [le _ _] := @aer_band_square R j _ _ lo step.
have bp := le_trans lo (aer_iterated_exp_lower j.+2 _).
rewrite /aer_band_level; nra.
Qed.
End BandSpacing.
