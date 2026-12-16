(** OpenAI (2026), Proposition 4.3 and Lemma 5.5. The separation
    factor and the comparison between consecutive bands. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates RateComparison SeparationScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section SeparationGrowth.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation X := (@aer_iterated_exp R).
Local Notation Y := (@aer_iterated_log R).
Local Notation F := (@aer_signed_rate R).

Local Notation b := (@aer_separation_scale R).

(** Source for [aer_separation_gap]: blueprint ex:new-band-spacing.
    A cubic lower bound suffices at the last logarithm. *)
Lemma aer_separation_gap (u : R) :
  402 <= u -> 5*u^+2+u <= E u.
Proof.
move=> high.
have up : 0 <= u by lra.
have bound := @real_exponential_power_lower R 3 u (ltac:(by [])) up.
have step := mulr_ge0 (sqr_ge0 u) (ltac:(by lra) : 0 <= u-270).
rewrite exprS expr2 in bound.
by nra.
Qed.

(** Source for [aer_separation_subpower]: blueprint eq:ct:b-choice.
    Compare the logarithm of the upper bound with a fixed positive
    multiple of the logarithm of the argument. *)
Lemma aer_separation_subpower j (u eps : R) :
  402 <= u -> 0 < eps -> eps^-1 <= u ->
  X j.+2 (5*u^+2) <= real_power (X j.+3 u) eps.
Proof.
move=> hi ep eu.
have gap := aer_separation_gap hi.
have inc : eps^-1 <= E (E u - 5*u^+2).
  have := real_exponential_tangent laws (E u - 5*u^+2); lra.
have bound := @aer_iterated_exp_amplify R j eps^-1 (5*u^+2) (E u)
  (ltac:(by nra)) (ltac:(by lra)) inc.
have eqn : X j.+1 (E u) = X j.+2 u.
  suff step k : X k (E u) = X k.+1 u by exact (step j.+1).
  by elim: k=> [|k ih] //; change (E (X k (E u)) = E (X k.+1 u)); rewrite ih.
rewrite eqn mulrC ler_pdivrMr // [leRHS]mulrC in bound.
change (is_true (E (X j.+1 (5*u^+2)) <= real_power (E (X j.+2 u)) eps)).
by rewrite (real_power_positive_base _ (real_exponential_positive laws _))
  (real_logarithm_exponential laws) real_exponential_order.
Qed.

(** Source for [aer_separation_factor]: blueprint eq:ex:iterated-spacing.
    One estimate covers all exponents up to the last logarithm,
    simultaneously at x and twice x. *)
Lemma aer_separation_factor Q (u c y : R) :
  (0 < Q)%N -> 402 <= u -> 0 <= c -> c <= u ->
  X (Q * 2).+1 u <= y -> y <= 2 * X (Q * 2).+1 u ->
  E (c*b Q y) <= X (Q * 2).+1 (7*u^+2).
Proof.
case: Q=> [|Q]; first by [].
move=> qp hi cp cu lo upper.
have bnd := @aer_separation_upper R Q.+1 u y qp hi lo upper.
pose j := (Q * 2)%N.
have depth : (Q.+1 * 2)%N = j.+2 by rewrite mulSn add2n.
rewrite depth in bnd *.
change (is_true (E (c*b Q.+1 y) <= E (X j.+2 (7*u^+2)))).
rewrite real_exponential_order.
apply: (le_trans (ler_wpM2l cp bnd)).
apply: (@aer_iterated_exp_amplify R j.+1 c (5*u^+2) (7*u^+2)); first by nra.
- by nra.
have := real_exponential_tangent laws (7*u^+2-5*u^+2); nra.
Qed.

(** Source for [aer_separation_choice]: OpenAI (2026), Proposition 4.3,
    blueprint eq:ct:b-choice. All three conditions hold for the same
    b. The upper power bound also holds with the argument doubled. *)
Theorem aer_separation_choice Q (eps : R) :
  (0 < Q)%N -> 0 < eps ->
  exists t0 : R, 1 < t0 /\ forall t, t0 <= t ->
    [ /\ (L t)^+201 <= b Q t, X (Q * 2)%N 0 <= b Q t/2,
      (L t)^+3 <= F Q (b Q t/2), 0 <= L (b Q t) / L t <= eps &
      forall y, t <= y -> y <= 2*t -> b Q y <= real_power t eps ].
Proof.
case: Q=> [|Q]; first by [].
move=> qp ep.
pose j := (Q * 2)%N.
pose v := Num.max 402 eps^-1.
have depth : (Q.+1 * 2)%N = j.+2 by rewrite mulSn add2n.
have v0 : 402 <= v by rewrite le_max lexx.
have ve : eps^-1 <= v by rewrite le_max lexx orbT.
have big := aer_iterated_exp_lower j.+3 v.
exists (X j.+3 v); split; first by lra.
move=> t large.
have tp : 0 < t by lra.
have t2 : t <= 2*t by lra.
have range0 : X j.+3 0 <= t.
  apply: le_trans large; rewrite aer_iterated_exp_order; lra.
pose u := Y j.+3 t.
have tx : X j.+3 u = t := aer_iterated_exp_log range0.
have vu : v <= u by rewrite -(aer_iterated_exp_order j.+3) tx.
have hi := le_trans v0 vu.
have [l1 low _ _] := @aer_separation_powers R j u t hi (ltac:(by rewrite tx)) (ltac:(by rewrite tx)).
have low0 : X (Q.+1 * 2)%N 0 <= (L t)^+3 by rewrite depth.
have [poly lim gain] := @aer_separation_lower R Q.+1 t l1 low0.
have all y (ty : t <= y) (yt : y <= 2*t) : b Q.+1 y <= real_power t eps.
  have le := @aer_separation_upper R Q.+1 u y qp hi
    (ltac:(by rewrite depth tx)) (ltac:(by rewrite depth tx)).
  rewrite depth in le.
  have sub := @aer_separation_subpower j u eps hi ep (le_trans ve vu).
  rewrite tx in sub; exact (le_trans le sub).
split=> //.
have bp := le_trans (exprn_ege1 201 l1) poly.
have t1 : 0 < L t by lra.
have b0 : 0 < b Q.+1 t by lra.
apply/andP; split.
- apply: divr_ge0 (ltW t1).
  by rewrite -real_exponential_order (real_exponential_zero laws)
    (real_exponential_logarithm laws b0).
rewrite ler_pdivrMr // -real_exponential_order (real_exponential_logarithm laws b0)
  -(real_power_positive_base _ tp).
exact (all _ (lexx t) t2).
Qed.
End SeparationGrowth.
