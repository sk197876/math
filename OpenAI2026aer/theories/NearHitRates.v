(** OpenAI (2026), Proposition 4.3. The losses in
    comparing a contact to a nearby stopping scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitRates.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation eps := (@aer_separation_epsilon R).

(** Source for [aer_far_coefficient]: blueprint ct:separated,
    before eq:ct:separated-estimate. The same coefficient
    applies at every node of the recursion. *)
Definition aer_far_coefficient (T : R) := (L T)^+2 / T.

(** Source for [aer_near_hit_cost]: blueprint eq:ct:nearhit-cost.
    The primitive of the error has this coefficient, where C
    bounds the quotient of the tilt by the envelope. *)
Definition aer_near_hit_cost (C T : R) := C/(L T)^+58.

(** Source for [aer_near_hit_range]: blueprint eq:ct:remote-side.
    A side equality must have a larger quotient of radii. *)
Definition aer_near_hit_range (T : R) := (L T)^+20.

Local Notation c := aer_far_coefficient.
Local Notation p := aer_near_hit_cost.
Local Notation H := aer_near_hit_range.

(** Source for [aer_near_hit_loss]: blueprint eq:ct:nearhit-cost.
    The logarithmic exponent 58 is obtained before any
    comparison of the two radii. *)
Lemma aer_near_hit_loss (C T : R) :
  0 < L T -> p C T * eps T = C*c T.
Proof.
move=> xp.
have split : (L T)^+60 = (L T)^+58 * (L T)^+2 := exprD _ 58 2.
have alg (x y z a : R) : 0 < x -> a/x*(x*y/z) = a*(y/z).
  by move=> pos; rewrite !mulrA divfK ?gt_eqF.
rewrite /p /eps /c split.
exact (alg _ _ _ _ (exprn_gt0 58 xp)).
Qed.

(** Source for [aer_near_hit_range_size]: blueprint
    eq:ct:nearhit-cost and eq:ct:nearhit-surplus. *)
Lemma aer_near_hit_range_size (T : R) :
  2 <= L T -> (L T)^+201 <= T ->
  [ /\ 0 < T, 0 <= c T <= 1/2 & 1 <= H T <= T ].
Proof.
move=> x2 power.
have x1 : 1 <= L T by lra.
have xp := lt_le_trans ltr01 x1.
have tp := lt_le_trans (exprn_gt0 _ xp) power.
split=> //.
- rewrite /c (divr_ge0 (sqr_ge0 _) (ltW tp)) /= ler_pdivrMr //.
  have le := le_trans (ler_weXn2l x1 (ltac:(by []) : (3 <= 201)%N)) power.
  have low := ler_wpM2r (sqr_ge0 (L T)) x2.
  by rewrite exprS in le; lra.
rewrite /H (exprn_ege1 20 x1) /=.
exact (le_trans (ler_weXn2l x1 (ltac:(by []) : (20 <= 201)%N)) power).
Qed.

(** Source for [aer_near_hit_absorption]: blueprint
    eq:ct:nearhit-surplus. The square of the loss in scale
    leaves eighteen powers of the logarithm to spare. *)
Lemma aer_near_hit_absorption (T C a : R) :
  1 <= L T -> 0 < a -> 2*C/a <= L T -> 2* p C T*(H T)^+2 <= a.
Proof.
move=> x1 ap big.
have xp := lt_le_trans ltr01 x1.
have share := le_trans big (ler_eXnr (ltac:(by []) : (0 < 18)%N) x1).
rewrite ler_pdivrMr // [leRHS]mulrC in share.
have split : (L T)^+58 = (L T)^+18 * ((L T)^+20)^+2.
  by rewrite -exprM -exprD.
rewrite /H /p [2*(C/_)]mulrA mulrAC ler_pdivrMr ?exprn_gt0 // split.
by rewrite [leRHS]mulrA; exact (ler_wpM2r (sqr_ge0 _) share).
Qed.

(** Source for [aer_near_hit_allowance]: blueprint
    eq:ct:nearhit-cost and last paragraph of ct:separated.
    Use a single upper bound for the cost and for the
    top value divided by the unit at the hit. *)
Theorem aer_near_hit_allowance (T C B a : R) :
  0 <= C -> 0 <= B -> 0 < a -> 2 <= L T -> (L T)^+201 <= T ->
  2*(C*E 1+B)/a <= L T ->
  exists q : R,
    [ /\ 0 <= q, p C T*E 1 <= q, B/T <= q & 2*q*(H T)^+2 <= a ].
Proof.
move=> cp bp ap x2 power big.
have x1 : 1 <= L T by lra.
have xp := lt_le_trans ltr01 x1.
have ce := mulr_ge0 cp (ltW (real_exponential_positive laws 1)).
have den := exprn_gt0 58 xp.
have dt := le_trans (ler_weXn2l x1 (ltac:(by []) : (58 <= 201)%N)) power.
exists (p (C*E 1+B) T); split.
- exact (divr_ge0 (addr_ge0 ce bp) (ltW den)).
- by rewrite /p mulrAC (ler_pM2r (ltac:(by rewrite invr_gt0) : 0 < ((L T)^+58)^-1))
    lerDl.
- rewrite /p; apply: ler_pM bp _ _ _.
  + by rewrite invr_ge0; exact (ltW (lt_le_trans den dt)).
  + by rewrite lerDr.
  by rewrite lef_pV2 //; exact (lt_le_trans den dt).
exact (aer_near_hit_absorption x1 ap big).
Qed.
End NearHitRates.
