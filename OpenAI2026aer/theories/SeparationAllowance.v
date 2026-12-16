(** OpenAI (2026), Proposition 4.3. A uniform matching tolerance
    for every ball in a comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationEnvelope SeparationMotion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationAllowance.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation j := (@aer_separation_depth R).
Local Notation floorR := (@aer_separation_bottom R).
Local Notation env := (@aer_separation_envelope R).
Variables (C b T : R).
Local Notation w := (E b * Num.sqrt (E (-T))).

(** Source for [aer_separation_tolerance]: blueprint
    eq:ct:majority-matching and eq:ct:motion-budget. All
    local tolerances can be raised to this one before
    comparing the lists. *)
Definition aer_separation_tolerance := C*(w/T^+2).
Local Notation e := aer_separation_tolerance.

(** Source for [aer_separation_tolerance_bound]: blueprint
    eq:ct:motion-budget, applied with K equal to two. *)
Lemma aer_separation_tolerance_bound (N J : R) (i : nat) (u : R) :
  0 <= C -> 0 <= N -> 0 <= J -> 1 <= T ->
  16+J*(20*N+7)+2*2 <= L T -> (L T)^+201 <= b -> b <= T ->
  (i <= 2*j N T+4)%N -> floorR b T / T^+4 <= u ->
  C*(u*Num.sqrt (env J T i u)) <= e.
Proof.
move=> cn np jp t1 high poly bt idx low.
have tp := lt_le_trans ltr01 t1.
have le := @aer_separation_motion R N J 2 b T i u np jp (ler0n R 2)
  t1 high poly bt idx low.
rewrite (real_power_positive_base _ tp) real_exponential_natural_multiple
  (real_exponential_logarithm laws tp) mulrC in le.
by apply: (ler_wpM2l cn); rewrite ler_pdivlMr ?exprn_gt0.
Qed.

(** Source for [aer_separation_tolerance_sum]: blueprint
    eq:ct:majority-matching and eq:ct:motion-budget. Each
    comparison costs two local tolerances. *)
Theorem aer_separation_tolerance_sum (a : R) (k : nat) :
  0 <= C -> 0 < a -> 1 <= T -> 2*(a^-1+1)*C <= T ->
  k%:R <= T/a+1 -> \sum_(i < k) (e+e) <= w.
Proof.
move=> cn ap t1 high count.
have tp := lt_le_trans ltr01 t1.
have wn := mulr_ge0 (ltW (real_exponential_positive laws b)) (sqrtr_ge0 (E (-T))).
have pn := divr_ge0 wn (sqr_ge0 T).
have k0 : k%:R <= T*(a^-1+1).
  by apply: (le_trans count); rewrite mulrDr mulr1 lerD2l.
have ks : k%:R*(C+C) <= T^+2.
  have le := ler_wpM2l (ltW tp) high.
  apply: (le_trans (ler_wpM2r (addr_ge0 cn cn) k0)).
  rewrite expr2; apply: (le_trans _ le).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
rewrite sumr_const card_ord -mulr_natl /e -mulrDl mulrA.
apply: (le_trans (ler_wpM2r pn ks)).
by rewrite mulrC divfK ?gt_eqF ?exprn_gt0.
Qed.
End SeparationAllowance.
