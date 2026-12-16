(** OpenAI (2026), Section 5.4. The transition price. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates ExcessAdjusted.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessTransitionPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation c := (@aer_far_coefficient R).

Variables (T F a : R).
Local Notation t := (@aer_excess_adjusted R a).
Local Notation G := (1/4*c a).
Hypotheses (tp : 0 < T) (logT : L T <= F/2)
  (large : 256 <= F) (low : F^+2 <= a) (high : a <= T) (first : E 128 <= F).
Variables (s M D Q Y J H f : R).
Local Notation W := (s^+2*E (-a)).
Local Notation tr := (s^+2*H).

(** Source for [aer_excess_transition_price]: blueprint eq:ex:transition.
    Keep the exponent twenty-four for the past integral.
    During the traversal a saving of twenty suffices. *)
Theorem aer_excess_transition_price :
    0 <= H -> 0 <= J -> f = 2*(s^+2*M)-s^+2*D-Q*(s^+2*Y)-J ->
    2*M-D-Q*Y+c t*H <= (a^+24)^-1*E (-a) ->
    [ /\ 0 <= G, 40 <= a/64*G, f <= s^+2*((a^+24)^-1*E (-a)) &
      f+G*tr <= (a^+20)^-1*W ].
Proof.
move=> hn jn eqn hi.
have [fa _ _ _ _] := @aer_excess_adjusted_room R T F a tp logT large low high.
have a1 := le_trans (ler1n R 256) (le_trans large fa).
have ap := lt_le_trans ltr01 a1.
have lg : 128 <= L a by rewrite -(real_logarithm_exponential laws 128)
  real_logarithm_order ?(real_exponential_positive laws) //; exact (le_trans first fa).
have [gn gp less] := @aer_excess_adjusted_gain R T F a tp logT large low high lg.
have small : f+G*tr <= s^+2*((a^+24)^-1*E (-a)).
  apply: (le_trans _ (ler_wpM2l (sqr_ge0 s) hi)).
  have eq0 : s^+2*(2*M-D-Q*Y+c t*H) = f+J+c t*tr by rewrite eqn; ring.
  rewrite eq0; apply: lerD; first by rewrite lerDl.
  exact (ler_wpM2r (mulr_ge0 (sqr_ge0 s) hn) less).
split=> //.
- apply: (le_trans _ small); rewrite lerDl.
  exact (mulr_ge0 gn (mulr_ge0 (sqr_ge0 s) hn)).
apply: (le_trans small); rewrite mulrCA.
apply: ler_wpM2r; first exact (mulr_ge0 (sqr_ge0 s) (ltW (real_exponential_positive laws _))).
by rewrite (lef_pV2 (exprn_gt0 24 ap) (exprn_gt0 20 ap)); apply: ler_weXn2l.
Qed.
End ExcessTransitionPrice.
