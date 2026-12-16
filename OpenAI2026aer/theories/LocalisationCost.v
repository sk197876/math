(** OpenAI (2026), Lemma 4.2. Payment for the distant
    translates by the constant density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.
From OpenAI2026aer Require Import LocalisationTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LocalisationCost.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Variable n : nat.
Variables C M b D k : R.

(** Source for [aer_localisation_cost]: blueprint
    eq:ct:localized-source. The constant M bounds the Gaussian
    with period and scale one. Here a is the mass of tau. *)
Theorem aer_localisation_cost :
  0 <= C -> 0 < M -> 0 < b -> 0 < k ->
  exists c : R, 0 < c /\ forall r l s t e d a : R,
    0 < r -> k*r <= l -> 1 <= t -> 0 < e -> e <= 1 ->
    0 < s -> s <= c * e^+2 * r / t^+2 ->
    0 < d -> a <= d*r^+n * E (D*t) ->
    [ /\ s <= r, 2*s <= l &
      C*((s^+n)^-1 * E (-((b*e*(r/s))^+2/4)))*M*a <= e/4*d ].
Proof.
move=> cp mp bp kp.
have [c [cp' job]] := @aer_localisation_radius R n (C*M) D b k
  (mulr_ge0 cp (ltW mp)) bp kp.
exists c; split=> // r l s t e d a rp kl t1 ep e1 sp small dp mass.
have [sr sl le] := job r l s t e rp kl t1 ep e1 sp small.
split=> //.
pose h := (b*e*(r/s))^+2/4.
have ip : 0 <= (s^+n)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have pos := mulr_ge0 (mulr_ge0 cp
  (mulr_ge0 ip (ltW (real_exponential_positive laws (-h))))) (ltW mp).
apply: (le_trans (ler_wpM2l pos mass)).
have hi := ler_wpM2r (ltW dp) le.
have eqn : C*((s^+n)^-1 * E (-h))*M*(d*r^+n * E (D*t)) =
    C*M*(r/s)^+n * E (D*t - h)*d.
  by rewrite (real_exponential_add laws) exprMn exprVn; ring.
by rewrite eqn.
Qed.

(** Source for [aer_localisation_source]: blueprint
    eq:ct:localized-source. The integral of the constant part of
    the background has value d. *)
Lemma aer_localisation_source (a tau e d h v q u : R) :
  0 <= tau -> 0 < e -> 0 < d ->
  `|v-q*u| <= e/4*tau + h*a -> h*a <= e/4*d ->
  v - e*(tau+d) <= q*u - (e/2)*(tau+d).
Proof.
move=> tp ep dp.
rewrite ler_norml=> /andP[_ high] low.
by nra.
Qed.
End LocalisationCost.
