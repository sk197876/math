(** OpenAI (2026), Lemma 5.5. The price at the first band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower RealPowerNaturalHausdorff.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale SeparationGrowth BandRoom BandFloor BandSpacing BandChoice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessBandChoice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).
Local Notation b := (@aer_separation_scale R).


Variables (N : nat) (eps : R).
Local Notation pow := (@real_power R).

(** Source for [aer_excess_first_band]: blueprint ex:new-band-spacing.
    A single enlarged ball for the first moment costs a
    fixed power of the threshold level. Even at multiplicity
    one the first band absorbs that power. *)
Lemma aer_excess_first_band (z : R) :
    0 < eps -> 0 <= z -> N%:R/eps <= z ->
    (F 1 (X 2 (z^+2)))^+N <= pow (@aer_band_level R 0 z 1) eps.
Proof.
move=> ep zn large.
have pay : N%:R <= eps*E (7*z).
  rewrite mulrC -ler_pdivrMr //.
  apply: (le_trans large).
  by have := real_exponential_tangent laws (7*z); lra.
have rate : F 1 (X 2 (z^+2)) = E (E z).
  by rewrite /aer_signed_rate mul1n aer_iterated_log_exp sqrtr_sqr (ger0_norm zn).
rewrite rate /aer_band_level expr1.
change (is_true ((E (E z))^+N <= pow (E (E (8*z))) eps)).
rewrite (real_power_positive_base _ (real_exponential_positive laws _))
  (real_logarithm_exponential laws) -real_exponential_natural_multiple
  real_exponential_order.
rewrite (_ : 8*z = 7*z+z); last by ring.
rewrite (real_exponential_add laws) mulrA.
exact (ler_wpM2r (ltW (real_exponential_positive laws _)) pay).
Qed.

(** Source for [aer_excess_band_choice]: blueprint ex:new-band-spacing.
    The bands can be fixed before the choice of a
    contact. Only their common lower threshold changes. *)
Theorem aer_excess_band_choice Q (c : R) :
    0 < eps -> exists T0, 1 < T0 /\ forall T, T0 <= T ->
    exists B, aer_band_spacing Q T c (eps/2) B /\
      (Q.+1 = 1%N -> (F Q.+1 T)^+N <= pow (B 0%N) eps).
Proof.
move=> ep.
pose j := (Q * 2)%N.
pose e := eps/2.
pose w := Num.max (Num.max 402 (8^+Q.+2)) (Num.max c e^-1).
pose v := Num.max w (N%:R/eps).
have v1 : 402 <= v by rewrite /v /w !le_max lexx.
have v2 : 8^+Q.+2 <= v by rewrite /v /w !le_max lexx orbT.
have v3 : c <= v by rewrite /v /w !le_max lexx orbT.
have v4 : e^-1 <= v by rewrite /v /w !le_max lexx !orbT.
have v5 : N%:R/eps <= v by rewrite /v le_max lexx orbT.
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
exists (fun i => aer_band_level j z i.+1); split.
- exact (@aer_band_choice_at R Q z c e (le_trans v1 vz) (le_trans v2 vz)
    (le_trans v3 vz) (divr_gt0 ep (ltr0n R 2)) (le_trans v4 vz)).
have nz : 0 <= z := sqrtr_ge0 _.
have step := aer_excess_first_band ep nz (le_trans v5 vz).
rewrite /j; move=> equality.
by rewrite (succn_inj equality).
Qed.
End ExcessBandChoice.
