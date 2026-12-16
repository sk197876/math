(** OpenAI (2026), proof of Proposition 4.3.
    Exponential growth bound for the mass in a node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals constructive_ereal ereal ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationDepth SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Growth.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation env := (@aer_separation_envelope R).
Local Notation depth := (@aer_separation_depth R).
Local Notation floorR := (@aer_separation_bottom R).

(** Source for [aer_contact_growth_price]: blueprint eq:ct:stopping-q.
    Once the envelope is at most one, the exponent two in
    the growth assumption for Lemma 4.2 suffices. *)
Lemma aer_contact_growth_price (n : nat) (C r T e : R) :
    0 <= C <= T -> 0 <= r -> e <= 1 ->
    C*r^+n * e <= E (-T)*r^+n * E (2*T).
Proof.
move=> /andP[cp ct] rp e1.
have small : C <= E T by have := real_exponential_tangent laws T; lra.
have mass := exprn_ge0 n rp.
have le := ler_wpM2l (mulr_ge0 cp mass) e1.
rewrite mulr1 in le.
have eq : -T+2*T = T by ring.
rewrite [E (-T)*_ * _]mulrAC -(real_exponential_add laws) eq.
exact (le_trans le (ler_wpM2r mass small)).
Qed.

(** Source for [aer_contact_growth]: blueprint eq:ct:node-hypotheses,
    eq:ct:small-envelope and eq:ct:stopping-q. The same
    growth bound applies at every index used by the recursion.
    The input may be the total mass on the representatives
    or that of its image in the covering space. *)
Theorem aer_contact_growth (n : nat) (N J b T C r : R) i (m : \bar R) :
    0 <= N -> 0 <= J -> 1 <= T ->
    16+J*(20*N+7) <= L T -> (L T)^+201 <= b -> b <= T ->
    (i <= 2*depth N T + 4)%N -> floorR b T / T^+4 <= r ->
    0 <= C <= T -> (m <= (C*r^+n * env J T i r)%:E)%E ->
    (m <= (E (-T)*r^+n * E (2*T))%:E)%E.
Proof.
move=> np jp t1 large lo up idx low price budget.
have log : 0 <= L T.
  have tp := lt_le_trans ltr01 t1.
  by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
have bp := le_trans (exprn_ge0 201 log) lo.
have size : 16+J*(20*N+7)+2*0 <= L T by rewrite mulr0 addr0.
have [_ rp small _] := @aer_separation_small R N J 0 b T i r np jp
  (lexx _) t1 size lo up idx low.
have e1 : env J T i r <= 1.
  apply: (le_trans (ltW small)).
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order; lra.
apply: (le_trans budget); rewrite lee_fin.
exact (@aer_contact_growth_price n C r T _ price (ltW rp) e1).
Qed.
End Growth.
