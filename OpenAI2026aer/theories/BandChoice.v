(** OpenAI (2026), Lemma 5.5. The numerical choice used in
    the induction at multiplicity Q+1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth BandRoom BandFloor BandSpacing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section BandChoice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).


(** Source for [aer_band_spacing]: blueprint ex:new-band-spacing.
    Number the Q+1 bands from 0 to Q. The coefficient c bounds
    the exponents in the powers of S_1 and S_h and eps denotes
    half of the prescribed small exponent. *)
Definition aer_band_spacing Q (T c eps : R) (B : nat -> R) :=
  let x := F Q.+1 T in
  let a := x^+2 in
  [ /\ 2*a < B 0%N, 2*x^+3 <= real_power (B 0%N) (1/10),
    2*B Q < T/2,
    forall i, (i <= Q)%N -> 0 < B i /\
      ((i < Q)%N -> 2*B i < B i.+1) &
    (0 < Q)%N ->
      b Q T + b Q a <= 2 * Num.sqrt a /\
      forall d, 0 <= d -> d <= c ->
        E (d*b Q a) <= real_power (B 0%N) eps /\
        forall i, (i < Q)%N ->
          E (d*b Q (2*B i)) <= real_power (B i.+1) eps ].

(** Source for [aer_band_choice_at]: blueprint ex:new-band-spacing.
    Starting from F, choose the bands forwards by multiplying the
    last logarithm by eight at each step. *)
Lemma aer_band_choice_at Q (z c eps : R) :
  402 <= z -> 8^+Q.+2 <= z -> c <= z -> 0 < eps -> eps^-1 <= z ->
  aer_band_spacing Q (X (Q * 2).+2 (z^+2)) c eps
    (fun i => aer_band_level (Q * 2)%N z i.+1).
Proof.
move=> hi wide cz ep ez.
pose j := (Q * 2)%N.
pose B := @aer_band_level R j z.
pose x := X j.+2 z.
have zp : 0 <= z by lra.
have first : B 0%N = x by rewrite /B /aer_band_level expr0 mul1r.
have [big start cube] := @aer_band_successor R j z 0 hi.
change (is_true (402 <= B 0%N)) in big.
change (is_true (4*(B 0%N)^+2 < B 1%N)) in start.
change (is_true (2*(B 0%N)^+3 <= real_power (B 1%N) (1/10))) in cube.
rewrite first in big start cube.
have rate : F Q.+1 (X j.+2 (z^+2)) = x.
  by rewrite /aer_signed_rate mulSn add2n -/j aer_iterated_log_exp sqrtr_sqr
    (ger0_norm zp).
rewrite /aer_band_spacing -/j rate -/B.
split.
- by apply: le_lt_trans start; nra.
- exact cube.
- exact (@aer_band_top R j z Q hi wide).
- move=> i _.
  have [pos gap _] := @aer_band_successor R j z i.+1 hi.
  change (is_true (402 <= B i.+1)) in pos.
  change (is_true (4*(B i.+1)^+2 < B i.+2)) in gap.
  split; first exact (lt_le_trans (ltac:(by lra) : (0:R) < 402) pos).
  move=> _; apply: le_lt_trans gap; nra.
move=> qp.
split.
- rewrite sqrtr_sqr (ger0_norm (ltac:(by lra) : 0 <= x)).
  exact (@aer_band_floor R Q z qp hi).
move=> d dp dc; have dz := le_trans dc cz.
split.
- apply: (@aer_band_next_factor R Q z d eps _ 0 qp hi dp dz ep ez).
  + by change (is_true (B 0%N <= x^+2)); rewrite first; nra.
  by change (is_true (x^+2 <= (B 0%N)^+2)); rewrite first.
move=> i _.
have [pos _ _] := @aer_band_successor R j z i.+1 hi.
change (is_true (402 <= B i.+1)) in pos.
apply: (@aer_band_next_factor R Q z d eps (2*B i.+1) i.+1 qp hi dp dz ep ez).
- by change (is_true (B i.+1 <= 2*B i.+1)); lra.
by change (is_true (2*B i.+1 <= (B i.+1)^+2)); nra.
Qed.

(** Source for [aer_band_choice]: blueprint ex:new-band-spacing.
    The lower threshold is uniform in T and in every coefficient
    d between zero and c. *)
Theorem aer_band_choice Q (c eps : R) :
  0 < eps -> exists T0, 1 < T0 /\ forall T, T0 <= T ->
    exists B, aer_band_spacing Q T c eps B.
Proof.
move=> ep.
pose j := (Q * 2)%N.
pose v := Num.max (Num.max 402 (8^+Q.+2)) (Num.max c eps^-1).
have v1 : 402 <= v by rewrite /v !le_max lexx.
have v2 : 8^+Q.+2 <= v by rewrite /v !le_max lexx orbT.
have v3 : c <= v by rewrite /v !le_max lexx orbT.
have v4 : eps^-1 <= v by rewrite /v !le_max lexx !orbT.
exists (X j.+2 (v^+2)); split.
- have := aer_iterated_exp_lower j.+2 (v^+2); nra.
move=> T large.
have lo : X j.+2 0 <= T.
  apply: le_trans large; by rewrite aer_iterated_exp_order sqr_ge0.
pose u := Y j.+2 T.
have ut : X j.+2 u = T := aer_iterated_exp_log lo.
have vu : v^+2 <= u by rewrite -(aer_iterated_exp_order j.+2) ut.
pose z := Num.sqrt u.
have vz : v <= z.
  have := ler_wsqrtr vu; by rewrite sqrtr_sqr (ger0_norm (ltac:(by lra) : 0 <= v)).
have eqn : X j.+2 (z^+2) = T by rewrite /z sqr_sqrtr //; exact (le_trans (sqr_ge0 v) vu).
rewrite -eqn.
exists (fun i => aer_band_level j z i.+1).
exact (@aer_band_choice_at Q z c eps (le_trans v1 vz) (le_trans v2 vz)
  (le_trans v3 vz) ep (le_trans v4 vz)).
Qed.
End BandChoice.
