(** OpenAI (2026), Proposition 4.3. Absorption of the geometric
    coefficient and of errors outside T Gaussian scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitDecay.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


(** Source for [aer_near_hit_decay]: blueprint ct:separated,
    after eq:ct:nearhit-bank. The exponent K accounts for any
    fixed power of T multiplying the error. *)
Lemma aer_near_hit_decay (T A K N k : R) :
  1 <= T -> 402 <= L T -> A <= L T -> 0 < k ->
  (K+N+1)/k <= L T ->
  A*pow T K*E (-(k*T)) <= pow T (-N).
Proof.
move=> t1 big at' kp large.
have tp := lt_le_trans ltr01 t1.
have xp : 0 <= L T by lra.
have sq : (L T)^+2 <= T.
  have hi := aer_separation_gap big.
  rewrite (real_exponential_logarithm laws tp) in hi.
  by lra.
rewrite ler_pdivrMr // in large.
have hi := ler_wpM2r xp large.
have hi' := ler_wpM2l (ltW kp) sq.
have le : A <= E (L T) by have := real_exponential_tangent laws (L T); lra.
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _))
  (ler_wpM2r (real_power_nonnegative T K) le))).
rewrite !(real_power_positive_base _ tp) -!(real_exponential_add laws)
  real_exponential_order.
by nra.
Qed.

(** Source for [aer_near_hit_geometric]: blueprint ct:separated,
    after eq:ct:nearhit-bank. The factor 1+T squared suffices
    on the inner part of the Gaussian integral. *)
Lemma aer_near_hit_geometric (T A N k gamma : R) :
  1 <= T -> 402 <= L T -> 0 <= A -> 32*A <= L T -> 0 < k ->
  (2+N+1)/k <= L T -> 0 <= gamma -> gamma <= E (-(k*T)) ->
  A*gamma*(1+T^+2) <= pow T (-N)/16.
Proof.
move=> t1 big an at' kp high gn small.
have tp := lt_le_trans ltr01 t1.
have cost := @aer_near_hit_decay T (32*A) 2 N k t1 big at' kp high.
have eqn : pow T 2 = T^+2.
  rewrite (real_power_positive_base _ tp).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
rewrite eqn in cost.
have bound := ler_pM (mulr_ge0 an gn) (addr_ge0 ler01 (sqr_ge0 T))
  (ler_wpM2l an small) (lerD (exprn_ege1 2 t1) (lexx (T^+2))).
apply: (le_trans bound).
rewrite ler_pdivlMr //; apply: (le_trans _ cost).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_near_hit_tail_decay]: blueprint
    eq:ct:nearhit-scalar and eq:ct:nearhit-bank. The growth
    exponent D includes the cost of the cut-off derivative
    and the ratio of the two radii. *)
Theorem aer_near_hit_tail_decay (T A D N : R) :
  1 <= T -> 402 <= L T -> 0 <= A -> 16*A <= L T -> N+1 <= L T ->
  4*(D+1) <= T -> A * E (D*T-T^+2/4) <= pow T (-N)/16.
Proof.
move=> t1 big an at' high dt.
have tp := lt_le_trans ltr01 t1.
have le : (0+N+1)/1 <= L T by rewrite add0r divr1.
have cost := @aer_near_hit_decay T (16*A) 0 N 1 t1 big at' ltr01 le.
rewrite (real_power_positive_base _ tp) mul0r (real_exponential_zero laws)
  mulr1 mul1r in cost.
have small : E (D*T-T^+2/4) <= E (-T).
  rewrite real_exponential_order.
  by have := ler_wpM2r (ltW tp) dt; rewrite expr2; nra.
apply: (le_trans (ler_wpM2l an small)).
by rewrite ler_pdivlMr // [leLHS]mulrC [leLHS]mulrA.
Qed.
End NearHitDecay.
