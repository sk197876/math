(** OpenAI (2026), Section 5.4. The parameter for the separated estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessAdjusted.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation c := (@aer_far_coefficient R).

(** Source for [aer_excess_adjusted]: blueprint eq:ex:threshold-cells.
    The extra logarithmic cost pays for the enlargement
    and the passage to the larger majority list. *)
Definition aer_excess_adjusted (a : R) := a-16*L a.
Local Notation adj := aer_excess_adjusted.

(** Source for [aer_excess_adjusted_cost]: blueprint eq:ex:threshold-cells. *)
Lemma aer_excess_adjusted_cost a : 0 < a -> E (-adj a) = a^+16*E (-a).
Proof.
move=> ap; rewrite /adj opprB [16*L a-a]addrC (real_exponential_add laws)
  real_exponential_natural_multiple (real_exponential_logarithm laws ap).
by rewrite mulrC.
Qed.

(** Source for [aer_excess_adjusted_radius]: blueprint eq:ex:rough-height. *)
Lemma aer_excess_adjusted_radius a : 0 < a -> Num.sqrt (E (-adj a)) = a^+8*Num.sqrt (E (-a)).
Proof.
move=> ap.
have eqn : a^+16 = (a^+8)^+2 by rewrite expr2 -exprD.
by rewrite (aer_excess_adjusted_cost ap) (@sqrtrM R _ _ (exprn_ge0 16 (ltW ap)))
  eqn sqrtr_sqr (ger0_norm (exprn_ge0 8 (ltW ap))).
Qed.

Variables (T F a : R).
Hypotheses (tp : 0 < T) (logT : L T <= F/2)
  (large : 256 <= F) (low : F^+2 <= a) (high : a <= T).

(** Source for [aer_excess_adjusted_room]: blueprint eq:ex:dilations
    and eq:ex:threshold-cells. This leaves room for the fourfold
    enlargement of the separated chart. *)
Theorem aer_excess_adjusted_room :
    [ /\ F <= a, a/2 <= adj a <= a, F <= adj a,
      L a/2 <= L (adj a) & 32*(4*a) <= E F ].
Proof.
have fp := lt_le_trans (ltr0n R 256) large.
have first := ler_wpM2r (ltW fp) large.
rewrite -expr2 in first.
have bound := le_trans first low.
have ap : 0 < a by move: fp; lra.
have ln : 0 <= L a by rewrite -real_logarithm_one real_logarithm_order ?ltr01 //; move: large; lra.
have cap : L a <= F/2.
  by apply: (le_trans _ logT); rewrite real_logarithm_order.
have half : a/2 <= adj a <= a by rewrite /adj; apply/andP; split; move: fp; lra.
split.
- by move: fp; lra.
- exact half.
- by apply: (le_trans _ (andP half).1); move: fp; lra.
- have hp := divr_gt0 ap (ltr0n R 2).
  have ha := lt_le_trans hp (andP half).1.
  have cmp : L (a/2) <= L (adj a) by rewrite real_logarithm_order //; exact (andP half).1.
  have le : L 2 <= L (a/2).
    by rewrite real_logarithm_order ?ltr0n //; move: large; lra.
  have eqn : L a = L 2+L (a/2).
    by rewrite -(real_logarithm_product (ltr0n R 2) hp); congr (L _); field.
  by lra.
have cost : 128 <= E (F/2) by have := real_exponential_tangent laws (F/2); move: large; lra.
have step : a <= E (F/2) by rewrite -[leLHS](real_exponential_logarithm laws ap)
  real_exponential_order.
have eqn : 32*(4*a) = 128*a by ring.
rewrite eqn; apply: (le_trans (ler_wpM2r (ltW ap) cost)).
apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) step)).
by rewrite -(real_exponential_add laws) real_exponential_order; lra.
Qed.

(** Source for [aer_excess_adjusted_gain]: blueprint eq:ex:transition.
    A quarter of the unadjusted coefficient suffices for
    the differential comparison. *)
Theorem aer_excess_adjusted_gain : 128 <= L a ->
    [ /\ 0 <= 1/4*c a, 40 <= a/64*(1/4*c a) & 1/4*c a <= c (adj a) ].
Proof.
move=> ln.
have [first half ge _ _] := aer_excess_adjusted_room.
have fp := lt_le_trans (ltr0n R 256) large.
have ap := lt_le_trans fp first; have jp := lt_le_trans fp ge.
have [_ _ _ le _] := aer_excess_adjusted_room.
have sp := sqr_ge0 (L a).
split.
- exact (mulr_ge0 (divr_ge0 ler01 (ler0n R 4)) (divr_ge0 sp (ltW ap))).
- have eqn : a/64*(1/4*c a) = (L a)^+2/(64*4).
    by rewrite /aer_far_coefficient; field; rewrite gt_eqF.
  rewrite eqn ler_pdivlMr ?mulr_gt0 ?ltr0n //.
  apply: (le_trans _ (lerXn2r 2 (ler0n R 128) (le_trans (ler0n R 128) ln) ln)).
  by rewrite !expr2; lra.
have ln0 := divr_ge0 (le_trans (ler0n R 128) ln) (ler0n R 2).
have pow0 := lerXn2r 2 ln0 (le_trans ln0 le) le.
have eqn : 1/4*c a = (L a/2)^+2/a by rewrite /aer_far_coefficient; field; rewrite gt_eqF.
rewrite eqn.
have nn : 0 <= a^-1 by rewrite invr_ge0 ltW.
apply: (le_trans (ler_wpM2r nn pow0)).
by apply: (ler_wpM2l (sqr_ge0 _)); rewrite (lef_pV2 ap jp); exact (andP half).2.
Qed.
End ExcessAdjusted.
