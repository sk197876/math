(** OpenAI (2026), Proposition 4.3. The initial
    majority in the physical chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationAllowance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationInitialTolerance.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation tol := (@aer_separation_tolerance R).
Local Notation root t := (Num.sqrt (E (-t))).

(** Source for [aer_separation_initial_tolerance]: blueprint
    eq:ct:majority-matching and eq:ct:motion-budget. The
    initial list has a smaller error than the lists given
    by Lemma 2.7 during the descent. *)
Lemma aer_separation_initial_tolerance (l t b C A : R) :
  0 < l -> 1 <= t -> 4 <= L t -> (L t)^+201 <= b ->
  0 < C -> A/C <= t -> A * l * root t <= tol C (b+L l) t.
Proof.
move=> lp t1 large poly cp price.
have tp := lt_le_trans ltr01 t1.
have x1 : 1 <= L t by lra.
have sq := le_trans (ler_weXn2l x1 (ltac:(by []) : (2 <= 201)%N)) poly.
have big := ler_wpM2r (le_trans ler01 x1) large.
have cost : t^+3 <= E b.
  rewrite -[t in t^+3](real_exponential_logarithm laws tp)
    -real_exponential_natural_multiple real_exponential_order.
  rewrite expr2 in sq; by lra.
rewrite ler_pdivrMr // in price.
have ac : A <= C*t by rewrite mulrC.
rewrite /aer_separation_tolerance (real_exponential_add laws)
  (real_exponential_logarithm laws lp) mulrA ler_pdivlMr ?exprn_gt0 //.
have factor := mulr_ge0 (ltW lp) (sqrtr_ge0 (E (-t))).
have one := ler_wpM2r factor (ler_wpM2l (ltW cp) cost).
have two := ler_wpM2r (mulr_ge0 factor (sqr_ge0 t)) ac.
rewrite !mulrA in two one *.
apply: le_trans _ one.
have eqn : C*t*t*t * l*root t = C*t * l*root t*t*t by ring.
by rewrite eqn.
Qed.
End SeparationInitialTolerance.
