(** OpenAI (2026), Proposition 4.3. The radii of nodes and of
    the intervening auxiliary balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope SeparationMesh.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationFloor.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (T b : R).
Local Notation a := (@aer_separation_bottom R b T).
Local Notation l s := (@aer_separation_mesh R T s).

(** Source for [aer_separation_floor_exp]: blueprint
    eq:ct:small-envelope. The length of a chain that stops
    at or above this lower bound is at most linear in T. *)
Lemma aer_separation_floor_exp :
  1 <= T -> 2 <= L T -> (L T)^+201 <= b -> E (-T) <= a/T^+4.
Proof.
move=> t1 x2 poly.
have tp := lt_le_trans ltr01 t1.
have x1 : 1 <= L T by lra.
have hi := le_trans (ler_weXn2l x1 (ltac:(by []) : (2 <= 201)%N)) poly.
have two := ler_wpM2r (le_trans ler01 x1) x2.
rewrite ler_pdivlMr ?exprn_gt0 // /a.
have eqn : T^+4 = E (4*L T).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
rewrite eqn -(real_exponential_add laws) real_exponential_order.
by rewrite expr2 in hi; lra.
Qed.

(** Source for [aer_separation_floor_child]: blueprint
    eq:ct:node-hypotheses. The radius at a contact belongs
    to the next generation, including a contact at the
    bottom. *)
Lemma aer_separation_floor_child (s : R) :
  a <= s -> a/T^+2 <= l s.
Proof. by move=> low; apply: ler_wpM2r=> //; rewrite invr_ge0 sqr_ge0. Qed.

(** Source for [aer_separation_floor_fixed]: blueprint
    eq:ct:bottom-sup. At a small node use a final radius
    equal to one sixteenth of the radius of the node. *)
Lemma aer_separation_floor_fixed r :
  4 <= T -> a/T^+2 <= r ->
  a/T^+4 <= r/16 /\ 2*(r/16) <= r.
Proof.
move=> t4 low.
have tp : 0 < T by lra.
have pp := exprn_gt0 2 tp.
have ap := real_exponential_positive laws (-T/2+3*b).
have rp := lt_le_trans (divr_gt0 ap pp) low.
have large : 16 <= T^+2.
  have hi := ler_wpM2r (ltW tp) t4; rewrite expr2; nra.
split; last by lra.
rewrite ler_pdivrMr ?exprn_gt0 //.
rewrite ler_pdivrMr // in low.
apply: (le_trans low).
have hi := ler_wpM2l (ltW rp) large.
have lo : r <= r/16*T^+2.
  by rewrite mulrAC ler_pdivlMr.
have eqn : T^+4 = T^+2*T^+2 by rewrite -exprD.
by rewrite eqn [leRHS]mulrA; exact (ler_wpM2r (ltW pp) lo).
Qed.
End SeparationFloor.
