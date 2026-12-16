(** OpenAI (2026), Proposition 4.3. Using the margin left at a
    contact after summation over the cells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationPayment.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (e d h V P S : R).
Hypotheses (ep : 0 < e) (dp : 0 < d) (hp : 0 <= h) (dv : d <= V)
  (sign : h+e/2*V <= P) (tail : `|P-S| <= e/4*d).

(** Source for [aer_separation_margin]: blueprint
    eq:ct:child-contact-bound. Keep a positive part of the
    margin after the cost of the lattice translates and
    the Gaussian tail from the cells. *)
Lemma aer_separation_margin (u : R) :
  S <= u*V+e/16*d -> h+e/8*V < u*V.
Proof.
move=> high.
have le := le_trans (ler_norm _) tail.
have paid := ler_wpM2l (ltW ep) dv.
have pos := mulr_gt0 ep dp.
by move: sign; nra.
Qed.

(** Source for [aer_separation_payment]: blueprint
    eq:ct:child-contact-bound. At a bottom contact all the
    cells are small nodes. Their sharper bound rules out
    such a contact. *)
Theorem aer_separation_payment (a s C p : R) :
  a <= s -> S <= C* p*V+e/16*d ->
  (a = s -> S <= e/16*V+e/16*d) ->
  a < s /\ h <= C* p*V.
Proof.
move=> low child bottom.
have vp := lt_le_trans dp dv.
have pos := mulr_gt0 ep vp.
split.
- rewrite lt_neqAle low andbT; apply/eqP=> eqn.
  have le := aer_separation_margin (bottom eqn).
  by move: hp; nra.
have le := aer_separation_margin child.
by nra.
Qed.

(** Source for [aer_separation_small_payment]: blueprint
    eq:ct:group-budget-sum. The exponent in the cost for
    small nodes leaves room for the fixed constant in
    the Gaussian sum. *)
Lemma aer_separation_small_payment (C p : R) :
  C* p <= e/16 -> S <= C* p*V+e/16*d ->
  S <= e/16*V+e/16*d.
Proof.
move=> price le; apply: (le_trans le).
by rewrite lerD2r; exact (ler_wpM2r (le_trans (ltW dp) dv) price).
Qed.
End SeparationPayment.
