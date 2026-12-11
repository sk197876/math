(** Allard (1972), proof of 5.2(2)(b), p. 447.
    The constant in the radial distribution equation is
    bounded by a multiple of the k-th power of the test
    radius. The growth estimate therefore forces it to zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
From Federer Require Import PositiveRadiusPowerLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma allard_5_2_2_radial_constant_zero (R : realType) (k : nat) (b c K : R) :
  (0 < k)%N -> 0 < b -> 0 <= K ->
  (forall r, 0 < r < b -> `|c| <= K*r^+k) -> c = 0.
Proof.
move=> k0 b0 K0 bound.
case: (eqVneq c 0)=> // c_nonzero.
have c0 : 0 < `|c| by rewrite normr_gt0.
have denom : 0 < 2*(K+1) by lra.
pose r := Num.min (b/2) (Num.min (1/2) (`|c|/(2*(K+1)))).
have b2 : 0 < b/2 by rewrite divr_gt0 // ltr0n.
have half : 0 < (1/2 : R) by rewrite divr_gt0 ?ltr01 ?ltr0n.
have c2 : 0 < `|c|/(2*(K+1)) by rewrite divr_gt0.
have r0 : 0 < r by rewrite /r !lt_min b2 half c2.
have rb : r <= b/2 by rewrite /r ge_min lexx.
have half_lt : (1/2 : R) < 1 by lra.
have r1 : r <= 1.
  apply: le_trans _ (ltW half_lt).
  by rewrite /r !ge_min lexx orbT.
have rc : r <= `|c|/(2*(K+1)) by rewrite /r !ge_min lexx !orbT.
have rb' : r < b by lra.
have at_r := bound r (ltac:(by rewrite r0 rb')).
have comparison := ler_wpM2l K0 (small_positive_power_le_radius k0 r0 r1).
have limit : r*(2*(K+1)) <= `|c| by rewrite -ler_pdivlMr.
nra.
Qed.
