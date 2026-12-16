(** OpenAI (2026), Proposition 4.3. The enlarged cells and
    the radius of the spatial cut-off. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationMesh ContactParameters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationReach.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (T s : R).
Local Notation h := (@aer_separation_mesh R T s).

(** Source for [aer_separation_reach]: blueprint
    eq:ct:cell-density. The same enlarged ball suffices
    for the scalar estimate and all comparison chains. *)
Lemma aer_separation_reach u :
  40 <= T -> 0 < s -> h <= u -> T*s + 20*u <= T^+4*u.
Proof.
move=> high sp low.
have t1 : 1 <= T by lra.
have tp := lt_le_trans ltr01 t1.
have s2 := exprn_gt0 2 tp.
have up := lt_le_trans (divr_gt0 sp s2) low.
rewrite /h ler_pdivrMr // in low.
have bound := ler_wpM2l (ltW tp) low.
have cap : T^+3+20 <= T^+4.
  have hi := ler_wpM2r (exprn_ge0 3 (ltW tp)) high.
  have big := exprn_ege1 3 t1.
  by rewrite [T^+4]exprS; lra.
apply: (le_trans _ (ler_wpM2r (ltW up) cap)).
have eqn : (T^+3+20)*u = T*(u*T^+2)+20*u by rewrite [T^+3]exprS; ring.
by rewrite eqn lerD2r.
Qed.

(** Source for [aer_separation_interior]: blueprint
    eq:ct:gaussian-cells. The cut-off is one on each
    enlarged ball and the mesh fits in the work ball. *)
Lemma aer_separation_interior N r :
  2 <= N -> 40 <= T -> 0 < s -> s <= r/pow T (4*N) ->
  T*s+s <= r /\ 20*h*(1+T) <= s /\ 2*h <= r.
Proof.
move=> n2 high sp sr.
have t1 : 1 <= T by lra.
have tp := lt_le_trans ltr01 t1.
have small : T+1 <= T^+2 by have := ler_wpM2l (ltW tp) high; rewrite expr2; nra.
have eqn : pow T 2 = T^+2.
  rewrite (real_power_positive_base _ tp).
  by rewrite real_exponential_natural_multiple (real_exponential_logarithm laws tp).
have room : T*s+s <= r.
  rewrite ler_pdivlMr ?(real_power_strictly_positive _ tp) // in sr.
  rewrite -[s in _+s]mul1r -mulrDl mulrC; apply: le_trans sr.
  apply: (ler_wpM2l (ltW sp)); apply: (le_trans small).
  by rewrite -eqn; apply: (aer_contact_power_le t1); lra.
have tr : T*s <= r by apply: le_trans room; rewrite lerDl (ltW sp).
have [_ hr wide _] := @aer_separation_mesh_bounds R T s r 0 20
  (ltac:(by lra)) (ltac:(by lra)) sp tr (lexx _) (ltW sp).
by split.
Qed.
End SeparationReach.
