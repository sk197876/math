(** OpenAI (2026), Proposition 4.3. One work radius for all
    cells in the ball of T Gaussian scales. *)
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

Section SeparationMesh.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (T s : R).

(** Source for [aer_separation_mesh]: blueprint
    eq:ct:gaussian-cells. Use one radius on the truncated
    ball. This costs a fixed power of T in the unweighted
    density estimate, absorbed by increasing the index. *)
Definition aer_separation_mesh := s/T^+2.
Local Notation h := aer_separation_mesh.

(** Source for [aer_separation_mesh_bounds]: blueprint
    eq:ct:gaussian-cells and eq:ct:node-hypotheses. *)
Lemma aer_separation_mesh_bounds (r b C : R) :
  4 <= T -> 2*C <= T -> 0 < s -> T*s <= r ->
  0 <= b -> b <= s ->
  [ /\ 0 < h, 2*h <= r, C*h*(1+T) <= s & b/T^+4 <= h ].
Proof.
move=> t4 high sp room bn bs.
have t1 : 1 <= T by lra.
have tp := lt_le_trans ltr01 t1.
have d1 := exprn_ege1 2 t1.
have dp := exprn_gt0 2 tp.
have hp := divr_gt0 sp dp.
have hs : h <= s.
  rewrite /h ler_pdivrMr //.
  exact (ler_peMr (ltW sp) d1).
split=> //.
- apply: (le_trans _ room).
  exact (ler_pM (ler0n R 2) (ltW hp) (ltac:(by lra) : 2 <= T) hs).
- have small : C*(1+T) <= T^+2.
    have hi := ler_wpM2r (addr_ge0 ler01 (ltW tp)) high.
    by have := ler_wpM2l (ltW tp) t1; rewrite expr2; nra.
  rewrite mulrAC; apply: (le_trans (ler_wpM2r (ltW hp) small)).
  by rewrite mulrC /h divfK ?gt_eqF.
have up := ler_weXn2l t1 (ltac:(by []) : (2 <= 4)%N).
have ip : 0 <= (T^+4)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
apply: (ler_pM bn ip bs).
by rewrite lef_pV2 //; exact (lt_le_trans dp up).
Qed.

(** Source for [aer_separation_mesh_scale]: blueprint
    eq:ct:cell-density. A ball enlarged eight times about a
    cell centre lies in the ball of radius T to the fourth
    times u about the contact centre when u is any radius
    between the mesh size and the radius of the node. *)
Lemma aer_separation_mesh_scale u :
  4 <= T -> 0 < s -> h <= u -> T*s + 8*u <= T^+4*u.
Proof.
move=> t4 sp low.
have t1 : 1 <= T by lra.
have tp := lt_le_trans ltr01 t1.
have s2 := exprn_gt0 2 tp.
have up := lt_le_trans (divr_gt0 sp s2) low.
rewrite /h ler_pdivrMr // in low.
have bound := ler_wpM2l (ltW tp) low.
have cap : T^+3+8 <= T^+4.
  have hi := ler_wpM2r (exprn_ge0 3 (ltW tp)) t4.
  have big := ler_eXnr (ltac:(by []) : (0 < 3)%N) t1.
  by rewrite [T^+4]exprS; lra.
apply: (le_trans _ (ler_wpM2r (ltW up) cap)).
have eqn : (T^+3+8)*u = T*(u*T^+2)+8*u by rewrite [T^+3]exprS; ring.
by rewrite eqn lerD2r.
Qed.

(** Source for [aer_separation_mesh_room]: blueprint
    eq:ct:contact-envelope and eq:ct:gaussian-cells. *)
Lemma aer_separation_mesh_room N r :
  1 <= N -> 1 <= T -> 0 < s -> s <= r/pow T (4*N) -> T*s <= r.
Proof.
move=> n1 t1 sp sr.
have tp := lt_le_trans ltr01 t1.
have pp := real_power_strictly_positive (4*N) tp.
have lg : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
have le : T <= pow T (4*N).
  rewrite (real_power_positive_base _ tp) -[leLHS](real_exponential_logarithm laws tp)
    real_exponential_order.
  by apply: (ler_peMl lg); lra.
rewrite ler_pdivlMr // mulrC in sr.
exact (le_trans (ler_wpM2r (ltW sp) le) sr).
Qed.
End SeparationMesh.
