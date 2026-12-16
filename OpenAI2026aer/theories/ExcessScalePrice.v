(** OpenAI (2026), Section 5.4. Gaussian lower and upper bounds. *)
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

Section ExcessScalePrice.
Variable R : realType.
Variable m : nat.
Variables (l s u p : R).
Local Notation D := ((l*u)^+m).
Local Notation a := ((l^+m)^-1).

(** Source for [aer_excess_scale_floor]: blueprint ex:barrier
    and eq:ex:rough-height. *)
Lemma aer_excess_scale_floor (v L w : R) :
    0 < l -> 0 < s -> 0 <= L -> 0 <= p -> L*(l*s)^+m <= v ->
    p/s^+m <= w -> L* p <= v*(a*w).
Proof.
move=> lp sp ln pn high low.
have pos := mulr_ge0 ln (exprn_ge0 m (mulr_ge0 (ltW lp) (ltW sp))).
have an : 0 <= a by rewrite invr_ge0 exprn_ge0 ?ltW.
apply: (le_trans _ (ler_pM pos (mulr_ge0 an (divr_ge0 pn (exprn_ge0 m (ltW sp))))
  high (ler_wpM2l an low))).
by rewrite exprMn le_eqVlt; apply/orP; left; apply/eqP; field;
  rewrite !(gt_eqF (exprn_gt0 m lp)) !(gt_eqF (exprn_gt0 m sp)).
Qed.

(** Source for [aer_excess_scale_peak]: blueprint ex:initialization.
    The denominator is the volume scale at the
    threshold u. *)
Lemma aer_excess_scale_peak (P w : R) :
    0 < l -> 0 < s -> 0 < u -> u/2 <= s ->
    0 <= p -> p*2^+m <= P -> w <= p/s^+m -> a*w <= P/D.
Proof.
move=> lp sp up half pn paid hi.
have an : 0 <= a by rewrite invr_ge0 exprn_ge0 ?ltW.
have pos := exprn_gt0 m lp.
have cp := exprn_gt0 m sp.
have small : u <= 2*s by move: half; lra.
have step := lerXn2r m (ltW up) (mulr_ge0 (ler0n R 2) (ltW sp)) small.
apply: (le_trans (ler_wpM2l an hi)).
rewrite ler_pdivlMr ?exprn_gt0 ?mulr_gt0 //.
rewrite [D]exprMn /a.
have id0 : (l^+m)^-1*(p/s^+m)*(l^+m*u^+m) = p*u^+m/s^+m by field; rewrite !gt_eqF.
rewrite id0 ler_pdivrMr //.
apply: (le_trans (ler_wpM2l pn step)).
by rewrite exprMn mulrA; exact (ler_wpM2r (ltW cp) paid).
Qed.

(** Source for [aer_excess_scale_outside]: blueprint eq:ex:rough-height. *)
Lemma aer_excess_scale_outside (q w M h : R) :
    0 <= a -> 0 <= w -> M <= s^+2 ->
    w*(1+q^+2) <= h -> a*w*M <= s^+2*(a*h).
Proof.
move=> an wn cap le.
have low : 1 <= 1+q^+2 by rewrite lerDl sqr_ge0.
have wh := le_trans (ler_peMr wn low) le.
rewrite mulrC; apply: (le_trans (ler_wpM2r (mulr_ge0 an wn) cap)).
exact (ler_wpM2l (sqr_ge0 s) (ler_wpM2l an wh)).
Qed.
End ExcessScalePrice.
