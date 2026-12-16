(** OpenAI (2026), Proposition 4.3. Comparison of the rates for
    different multiplicities, and inversion at a prescribed level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section RateComparison.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).

(** Source for [aer_iterated_exp_pair]: blueprint sx:new-rate.
    Increasing the multiplicity adds two exponentials. *)
Lemma aer_iterated_exp_pair j x : X j (E (E x)) = X j.+2 x.
Proof. by elim: j=> [|j ih] //; change (E (X j (E (E x))) = E (X j.+2 x)); rewrite ih. Qed.

(** Source for [aer_iterated_exp_amplify]: blueprint ex:new-band-spacing,
    eq:ex:iterated-spacing. The increase of the innermost argument
    bounds the ratio of the two outer exponentials. *)
Lemma aer_iterated_exp_amplify j (c u v : R) :
  0 <= u -> u <= v -> c <= E (v-u) -> c * X j.+1 u <= X j.+1 v.
Proof.
move=> un uv ce.
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws (X j u))) ce)).
change (is_true (E (v-u) * E (X j u) <= E (X j v))).
rewrite -(real_exponential_add laws) real_exponential_order.
have := aer_iterated_exp_increment j un uv.
by lra.
Qed.

(** Source for [aer_iterated_exp_power]: blueprint ex:new-band-spacing.
    At depth at least two, doubling the innermost argument
    absorbs every fixed integral power for large arguments. *)
Lemma aer_iterated_exp_power j (n : nat) (u : R) :
  n%:R <= u -> (X j.+2 u)^+n <= X j.+2 (2*u).
Proof.
move=> nu.
have up := le_trans (ler0n R n) nu.
change (is_true ((E (X j.+1 u))^+n <= E (X j.+1 (2*u)))).
rewrite -real_exponential_natural_multiple real_exponential_order.
apply: (@aer_iterated_exp_amplify j n%:R u (2*u) up); first by lra.
have step : 2*u-u = u by ring.
rewrite step; have := real_exponential_tangent laws u.
by lra.
Qed.

(** Source for [aer_signed_rate_step]: blueprint ct:separated,
    lower-multiplicity estimates following eq:ct:b-choice.
    The two additional exponential and logarithmic compositions
    decrease the rate once the last logarithm is at least four. *)
Lemma aer_signed_rate_step Q (t : R) :
  X (Q.+1 * 2)%N 4 <= t -> F Q.+1 t <= F Q t.
Proof.
pose j := (Q * 2)%N.
have depth : (Q.+1 * 2)%N = j.+2 by rewrite mulSn add2n.
rewrite depth=> bound.
have lo : X j.+2 0 <= t by apply: le_trans bound; rewrite aer_iterated_exp_order; lra.
pose x := Y j.+2 t.
have tx : X j.+2 x = t := aer_iterated_exp_log lo.
have x4 : 4 <= x by rewrite -(aer_iterated_exp_order j.+2) tx.
have x0 : 0 <= x by lra.
have root := sqr_sqrtr x0.
have gap : 1 <= x - Num.sqrt x by nra.
have two : 2 * E (Num.sqrt x) <= E x.
  have e : 2 <= E (x - Num.sqrt x).
    have := real_exponential_tangent laws (x - Num.sqrt x); lra.
  have le := ler_wpM2r (ltW (real_exponential_positive laws (Num.sqrt x))) e.
  by rewrite -(real_exponential_add laws) subrK in le.
have sq : (E (E (Num.sqrt x)))^+2 <= E (E x).
  by rewrite expr2 -(real_exponential_add laws) real_exponential_order; lra.
have small := ler_wsqrtr sq.
rewrite sqrtr_sqr (gtr0_norm (real_exponential_positive laws _)) in small.
have y : Y j t = E (E x) by rewrite -tx -aer_iterated_exp_pair aer_iterated_log_exp.
by rewrite /aer_signed_rate depth -/j -/x y -aer_iterated_exp_pair aer_iterated_exp_order.
Qed.

(** Source for [aer_signed_rate_lower_count]: blueprint ct:separated.
    One threshold suffices for all smaller multiplicities. *)
Theorem aer_signed_rate_lower_count Q q t :
  (q <= Q)%N -> X (Q * 2)%N 4 <= t -> F Q t <= F q t.
Proof.
elim: Q=> [|Q ih] le ht.
- by move: le; rewrite leqn0=> /eqP ->.
case: (eqVneq q Q.+1)=> [->|ne]; first exact (lexx _).
have lt : (q < Q.+1)%N by rewrite ltn_neqAle ne le.
apply: (le_trans (@aer_signed_rate_step Q t ht)).
apply: (ih lt).
apply: (le_trans _ ht); rewrite mulSn add2n -aer_iterated_exp_pair aer_iterated_exp_order.
exact (aer_iterated_exp_lower 2 4).
Qed.

(** Source for [aer_rate_preimage]: blueprint eq:ex:exact-inverse. *)
Definition aer_rate_preimage Q (u : R) := X (Q * 2)%N ((Y (Q * 2)%N u)^+2).

(** Source for [aer_rate_preimage_value]: blueprint eq:ex:exact-inverse.
    This is the inverse identity starting with the prescribed value. *)
Lemma aer_rate_preimage_value Q u :
  X (Q * 2)%N 0 <= u -> F Q (aer_rate_preimage Q u) = u.
Proof.
move=> lo.
have pos : 0 <= Y (Q * 2)%N u.
  by rewrite -(aer_iterated_exp_order (Q * 2)%N) (aer_iterated_exp_log lo).
by rewrite /aer_signed_rate /aer_rate_preimage aer_iterated_log_exp
  sqrtr_sqr (ger0_norm pos) (aer_iterated_exp_log lo).
Qed.

(** Source for [aer_rate_preimage_order]: blueprint eq:ex:exact-inverse.
    Comparison on the nonnegative part of the logarithmic range. *)
Lemma aer_rate_preimage_order Q u v :
  X (Q * 2)%N 0 <= u -> u <= v ->
  aer_rate_preimage Q u <= aer_rate_preimage Q v.
Proof.
move=> lo uv.
have pos : 0 <= Y (Q * 2)%N u.
  by rewrite -(aer_iterated_exp_order (Q * 2)%N) (aer_iterated_exp_log lo).
have le : Y (Q * 2)%N u <= Y (Q * 2)%N v.
  by rewrite -(aer_iterated_exp_order (Q * 2)%N) (aer_iterated_exp_log lo)
    (aer_iterated_exp_log (le_trans lo uv)).
rewrite /aer_rate_preimage aer_iterated_exp_order.
exact (lerXn2r 2 pos (le_trans pos le) le).
Qed.
End RateComparison.
