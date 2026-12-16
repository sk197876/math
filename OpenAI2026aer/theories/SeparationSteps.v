(** OpenAI (2026), Proposition 4.3. A geometric sequence of
    radii for the comparison of majority lists. *)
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

Section SeparationSteps.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (r s a : R).
Local Notation q := (E (-a)).

(** Source for [aer_separation_step]: blueprint ct:new-matching
    and ct:separated after eq:ct:nearhit-surplus. Cap the
    sequence at the required final work radius s. *)
Definition aer_separation_step (i : nat) := Num.max s (r*q^+i).
Local Notation d := aer_separation_step.
Hypotheses (sp : 0 < s) (sr : s <= r) (ap : 0 < a) (a2 : a <= 1/2).

(** Source for [aer_separation_step_size]: blueprint
    eq:ct:majority-overlap. This controls the displacement
    of the centre relative to the smaller radius. *)
Lemma aer_separation_step_size (i : nat) :
  [ /\ s <= d i <= r, d i.+1 <= d i, d i <= 2*d i.+1 &
    d i-d i.+1 <= 2*a*d i.+1 ].
Proof.
have rp := lt_le_trans sp sr.
have qp := real_exponential_positive laws (-a).
have q1 : q <= 1.
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order oppr_le0 ltW.
have qh := real_exponential_tangent laws (-a).
pose u := r*q^+i.
have un : 0 <= u := mulr_ge0 (ltW rp) (exprn_ge0 _ (ltW qp)).
have eqn : d i.+1 = Num.max s (q*u).
  by rewrite /d /u exprS mulrCA.
have su : s <= d i by rewrite /d le_max lexx.
have su' : s <= d i.+1 by rewrite /d le_max lexx.
have u' : q*u <= d i.+1 by rewrite eqn le_max lexx orbT.
have qd : q*d i <= d i.+1.
  case: (leP u s)=> us.
  - rewrite /d (max_l us).
    by apply: (le_trans _ su'); have := ler_wpM2r (ltW sp) q1; rewrite mul1r.
  by rewrite /d (max_r (ltW us)).
have pos := ltW (lt_le_trans sp su).
have half : d i <= 2*d i.+1.
  have := ler_wpM2r pos qh.
  have := ler_wpM2r pos a2; by nra.
split=> //.
- rewrite su /= /d ge_max sr /=.
  have := ler_wpM2l (ltW rp) (exprn_ile1 i (ltW qp) q1).
  by rewrite mulr1.
- rewrite eqn ge_max su /=.
  have hi := ler_wpM2r un q1; rewrite mul1r in hi.
  by apply: (le_trans hi); rewrite /d le_max lexx orbT.
have := ler_wpM2r pos qh.
have := ler_wpM2l (ltW ap) half; nra.
Qed.

(** Source for [aer_separation_step_count]: blueprint
    eq:ct:motion-budget. At most T/a+1 steps suffice for
    every endpoint with s at least exp(-T). *)
Theorem aer_separation_step_count (T : R) :
  1 <= T -> r <= 1 -> E (-T) <= s ->
  exists k : nat, [ /\ d 0%N = r, d k = s & k%:R <= T/a+1 ].
Proof.
move=> t1 r1 low.
have tn := le_trans ler01 t1.
have /andP[lo hi] := truncn_itv (divr_ge0 tn (ltW ap)).
pose i := Num.truncn (T/a).
exists i.+1; split.
- by rewrite /d expr0 mulr1 (max_r sr).
- have large : T < i.+1%:R*a by rewrite -ltr_pdivrMr.
  have term : q^+i.+1 <= s.
    apply: (le_trans _ low).
    rewrite -real_exponential_natural_multiple real_exponential_order.
    by rewrite mulrN lerN2 ltW.
  rewrite /d; apply: max_l.
  apply: (le_trans _ term).
  by have := ler_wpM2r (exprn_ge0 i.+1 (ltW (real_exponential_positive laws (-a)))) r1;
    rewrite mul1r.
by rewrite -natr1 lerD2r.
Qed.
End SeparationSteps.
