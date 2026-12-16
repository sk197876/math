(** OpenAI (2026), Proposition 4.3. Choice of b at the step
    from Q to Q+1, and its upper bound for the spacing of the bands. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates RateComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section SeparationScale.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).

Local Notation inv := (@aer_rate_preimage R).

(** Source for [aer_separation_scale]: blueprint ct:separated,
    proof of eq:ct:b-choice, and ex:new-multipliers. Here Q is
    the largest of the smaller reference multiplicities. *)
Definition aer_separation_scale (Q : nat) (t : R) :=
  1 + (L t)^+201 + 4 * inv Q ((L t)^+3).
Local Notation b := aer_separation_scale.

(** Source for [aer_separation_lower]: blueprint eq:ct:b-choice.
    The factor four in b leaves room to halve the argument. *)
Lemma aer_separation_lower Q t :
  1 <= L t -> X (Q * 2)%N 0 <= (L t)^+3 ->
  [ /\ (L t)^+201 <= b Q t, X (Q * 2)%N 0 <= b Q t/2 &
    (L t)^+3 <= F Q (b Q t/2) ].
Proof.
move=> l1 lo.
have pos := exprn_ge0 201 (le_trans ler01 l1).
have zero : X (Q * 2)%N 0 <= inv Q ((L t)^+3).
  by rewrite /aer_rate_preimage aer_iterated_exp_order sqr_ge0.
have pn := le_trans (aer_iterated_exp_lower (Q * 2)%N (0:R)) zero.
have half : inv Q ((L t)^+3) <= b Q t/2.
  by rewrite /aer_separation_scale; lra.
split.
- by rewrite /aer_separation_scale; lra.
- exact (le_trans zero half).
have val0 := @aer_rate_preimage_value R Q _ lo.
rewrite -[leLHS]val0.
exact (@aer_signed_rate_monotone R Q _ _ zero half).
Qed.

(** Source for [aer_separation_log_interval]: blueprint
    ex:new-band-spacing. Use the same estimate throughout
    the interval from x to twice x. *)
Lemma aer_separation_log_interval (u t : R) :
  2 <= u -> E u <= t -> t <= 2 * E u -> u <= L t <= u^+2.
Proof.
move=> u2 lo hi.
have tp := lt_le_trans (real_exponential_positive laws u) lo.
have sq : 2 * E u <= E (u^+2).
  apply: (@aer_iterated_exp_amplify R 0 2 u (u^+2)); first by lra.
  - by nra.
  have := real_exponential_tangent laws (u^+2-u); nra.
apply/andP; split.
- by rewrite -real_exponential_order (real_exponential_logarithm laws tp).
rewrite -real_exponential_order (real_exponential_logarithm laws tp).
exact (le_trans hi sq).
Qed.

(** Source for [aer_separation_powers]: blueprint ex:new-band-spacing,
    estimate preceding eq:ex:iterated-spacing. Doubling the innermost
    argument suffices for both fixed powers of the logarithm. *)
Lemma aer_separation_powers j (u t : R) :
  402 <= u -> X j.+3 u <= t -> t <= 2 * X j.+3 u ->
  [ /\ 1 <= L t, X j.+2 0 <= (L t)^+3,
    (L t)^+3 <= X j.+2 (2*u) & (L t)^+201 <= X j.+2 (2*u) ].
Proof.
move=> u0 lo hi.
have up : 0 <= u by lra.
have ui := aer_iterated_exp_lower j.+2 u.
have /andP[low high] := @aer_separation_log_interval (X j.+2 u) t
  (ltac:(by lra)) lo hi.
have l1 : 1 <= L t by lra.
have lp := le_trans ler01 l1.
split=> //.
- have first : X j.+2 0 <= X j.+2 u by rewrite aer_iterated_exp_order.
  apply: (le_trans first); apply: (le_trans low).
  have le := ler_wpM2l lp (exprn_ege1 2 l1).
  by rewrite mulr1 in le; rewrite exprS.
- apply: (le_trans (lerXn2r 3 lp (sqr_ge0 _) high)).
  rewrite -exprM.
  exact (@aer_iterated_exp_power R j 6 u (ltac:(by lra))).
apply: (le_trans (lerXn2r 201 lp (sqr_ge0 _) high)).
rewrite -exprM.
exact (@aer_iterated_exp_power R j 402 u u0).
Qed.

(** Source for [aer_separation_upper]: blueprint ex:new-band-spacing.
    The bound with coefficient five holds simultaneously at x and 2x.
    The inverse takes the square of a logarithm bounded by twice u. *)
Lemma aer_separation_upper Q (u t : R) :
  (0 < Q)%N -> 402 <= u ->
  X (Q * 2).+1 u <= t -> t <= 2 * X (Q * 2).+1 u ->
  b Q t <= X (Q * 2)%N (5*u^+2).
Proof.
case: Q=> [|Q]; first by [].
move=> _ u0 lo hi.
pose j := (Q * 2)%N.
have depth : (Q.+1 * 2)%N = j.+2 by rewrite mulSn add2n.
rewrite depth in lo hi.
have [l1 low cubic poly] := @aer_separation_powers j u t u0 lo hi.
have pre : inv Q.+1 ((L t)^+3) <= X j.+2 (4*u^+2).
  have bound := @aer_rate_preimage_order R Q.+1 _ _ (eq_ind_r
    (fun k : nat => X k 0 <= (L t)^+3) low depth) cubic.
  apply: (le_trans bound).
  by rewrite /aer_rate_preimage depth aer_iterated_log_exp; have -> : (2*u)^+2 = 4*u^+2 by ring.
have poly0 : (L t)^+201 <= X j.+2 (4*u^+2).
  by apply: (le_trans poly); rewrite aer_iterated_exp_order; nra.
have temp := aer_iterated_exp_lower j.+2 (4*u^+2).
have pos : 1 <= X j.+2 (4*u^+2) by nra.
rewrite /aer_separation_scale depth.
apply: (le_trans _ (@aer_iterated_exp_amplify R j.+1 6 (4*u^+2) (5*u^+2) _ _ _)).
- by lra.
- by nra.
- by nra.
have := real_exponential_tangent laws (5*u^+2-4*u^+2); nra.
Qed.
End SeparationScale.
