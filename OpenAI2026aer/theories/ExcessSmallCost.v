(** OpenAI (2026), Lemma 5.2. Comparison with the scalar remainder. *)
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

Section ExcessSmallCost.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (T F : R) (P : nat).
Local Notation d := (E (-T)).

(** Source for [aer_excess_small_cost]: blueprint eq:ex:maximiser-bounds.
    The background density can be charged to any prescribed
    inverse power of the logarithmic level. *)
Lemma aer_excess_small_cost a :
    1 <= T -> 4 <= F -> L T <= F -> F^+4 <= T ->
    P%:R <= F -> 0 < a <= T/2 ->
    d <= (a^+P)^-1*E (-a).
Proof.
move=> t1 low high up small /andP[ap cap].
have tp := lt_le_trans ltr01 t1.
have ln : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
have le : P%:R * L T <= F^+2 by rewrite expr2; exact (ler_pM (ler0n R P) ln small high).
have sq : F^+2 <= T/2.
  have hi : 2 <= F^+2 by nra.
  have p := ler_wpM2r (sqr_ge0 F) hi; rewrite -exprD in p; lra.
rewrite mulrC ler_pdivlMr ?exprn_gt0 //.
have bound := lerXn2r P (ltW ap) (ltW tp) (ltac:(by lra) : a <= T).
apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) bound)).
have eqn : T^+P = E (P%:R*L T).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
by rewrite eqn -(real_exponential_add laws) real_exponential_order; lra.
Qed.

(** Source for [aer_excess_scaled_cost]: blueprint eq:ex:derivatives. *)
Theorem aer_excess_scaled_cost a t I :
    1 <= T -> 4 <= F -> L T <= F -> F^+4 <= T ->
    P%:R <= F -> 0 < a <= T/2 -> I = E (2*t-a) ->
    E t^+2*d <= (a^+P)^-1*I.
Proof.
move=> t1 low high up small cap ->.
rewrite (real_exponential_add laws) real_exponential_natural_multiple mulrCA.
exact (ler_wpM2l (sqr_ge0 _) (aer_excess_small_cost t1 low high up small cap)).
Qed.

(** Source for [aer_excess_scalar_gain]: blueprint
    eq:ex:maximiser-bounds. A fixed loss suffices
    whenever the positive charge pays the benchmark. *)
Lemma aer_excess_scalar_gain (C u v x : R) :
    0 <= u -> d <= u -> u <= C*v+x -> x <= d/2 -> u <= (2*C)*v.
Proof. by move=> un low high cost; rewrite -mulrA; lra. Qed.

(** Source for [aer_excess_scalar_level]: blueprint eq:ex:derivatives. *)
Lemma aer_excess_scalar_level (C u v t a I : R) :
    1 <= T -> 4 <= F -> L T <= F -> F^+4 <= T ->
    P%:R <= F -> 0 < a <= T/2 -> I = E (2*t-a) ->
    u <= C*v+d -> E t^+2*u <= C*(E t^+2*v)+(a^+P)^-1*I.
Proof.
move=> t1 low high up small cap eqn bound.
apply: (le_trans (ler_wpM2l (sqr_ge0 _) bound)).
rewrite mulrDr mulrCA lerD2l.
exact (@aer_excess_scaled_cost a t I t1 low high up small cap eqn).
Qed.
End ExcessSmallCost.
