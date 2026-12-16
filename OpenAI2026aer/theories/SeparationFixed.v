(** OpenAI (2026), Proposition 4.3. The auxiliary balls of a
    small node and the loss in their count. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth SeparationEnvelope SeparationDensity ContactTopDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationFixed.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation j := (@aer_separation_depth R).
Local Notation floorR := (@aer_separation_bottom R).
Local Notation env := (@aer_separation_envelope R).
Variables (m : nat) (J T C : R).

(** Source for [aer_separation_fixed_density]: blueprint
    eq:ct:bottom-sup. The total mass of a node bounds every
    auxiliary ball with comparable radius. *)
Lemma aer_separation_fixed_density i (u r B : R) :
  0 <= C -> 4 <= T -> 4* m%:R+1 <= J -> 0 < r ->
  r/16 <= u -> u <= r -> B <= C*r^+m*env J T i r ->
  B <= C*u^+m*env J T i.+1 u.
Proof.
move=> cn t4 gain rp ur low mass.
have t1 : 1 <= T by lra.
have tp := lt_le_trans ltr01 t1.
have up := lt_le_trans (divr_gt0 rp (ltr0n R 16)) ur.
have t2 : 16 <= T^+2 by have := ler_wpM2r (ltW tp) t4; rewrite expr2; nra.
have bound := le_trans t2 (ler_weXn2l t1 (ltac:(by []) : (2 <= 4)%N)).
rewrite ler_pdivrMr // mulrC in ur.
have upper := le_trans ur (ler_wpM2r (ltW up) bound).
have en := ltW (@aer_contact_envelope_positive R J T i r).
have inc := @aer_contact_envelope_antitone R J T t1 i u r up low.
have cmp := lerXn2r m (ltW rp) (le_trans (ltW rp) upper) upper.
apply: (le_trans mass).
apply: (le_trans (ler_pM (mulr_ge0 cn (exprn_ge0 m (ltW rp))) en (ler_wpM2l cn cmp) inc)).
exact (@aer_separation_volume R m J T C t1 cn i u gain up).
Qed.

(** Source for [aer_separation_fixed_per_volume]: blueprint
    eq:ct:node-hypotheses. The total density at a node is
    small enough for any of the fixed local estimates. *)
Theorem aer_separation_fixed_per_volume (N b a : R) i u :
  0 <= N -> 0 <= J -> 0 <= C -> 0 < a -> 1 <= T ->
  16+J*(20*N+7)+2*2 <= L T -> (L T)^+201 <= b -> b <= T ->
  C/a <= b -> (i <= 2*j N T+4)%N -> floorR b T/T^+4 <= u ->
  C*env J T i u <= a.
Proof.
move=> nn jn cn ap t1 high poly bt small idx low.
have [_ _ tiny _] := @aer_separation_small R N J 2 b T i u nn jn (ler0n R 2)
  t1 high poly bt idx low.
have ratio := divr_ge0 cn (ltW ap).
have bp := le_trans ratio small.
have le : C/a <= E (2*b) by have := real_exponential_tangent laws (2*b); lra.
rewrite ler_pdivrMr // in le.
apply: (le_trans (ler_wpM2l cn (ltW tiny))).
have ep := real_exponential_positive laws (2*b).
by rewrite mulNr real_exponential_negative_inverse ler_pdivrMr // [leRHS]mulrC.
Qed.
End SeparationFixed.
