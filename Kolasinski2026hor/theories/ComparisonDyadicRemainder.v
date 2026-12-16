(** Kolasiński, Lemma 10.13(1). Uniformly bound the highest
    derivatives on the shrinking balls and choose the comparison
    scale for an arbitrary sufficiently small radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import RealNormUP DyadicScaleBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicRemainder.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Variable hY : is_real_seminorm NY.
Variable D : nat -> X -> Y.
Variables r M B : R.
Local Notation s i := (((2:R)^-1)^+i*r).

Theorem mk2_10_13_comparison_dyadic_highest_bound :
  0 < r -> 0 <= M -> (forall x, NX x <= r/4 -> NY (D 0%N x) <= B) ->
  (forall i x, NX x <= s i/4 -> NY (D i.+1 x-D i x) <= M*s i) ->
  forall i x, NX x <= s i/4 -> NY (D i x) <= B+2*M*r.
Proof.
move=> r0 M0 first_bound incremental.
have half0 : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
have s_positive i : 0 < s i := mulr_gt0 (exprn_gt0 i half0) r0.
have halves i : s i.+1 = s i/2 by rewrite exprS; ring.
have nested i : s i.+1/4 <= s i/4.
  have p := s_positive i.
  rewrite halves; lra.
have prefix i x : NX x <= s i/4 -> NY (D i x) <= B+2*M*(r-s i).
  elim: i=> [|i IH] near.
  - rewrite expr0 mul1r subrr mulr0 addr0.
    exact: first_bound x (ltac:(by move: near; rewrite expr0 mul1r)).
  have previous := le_trans near (nested i).
  have triangle := real_seminorm_triangle hY (D i.+1 x-D i x) (D i x).
  rewrite subrK in triangle.
  apply: le_trans triangle (le_trans (lerD (incremental i x previous) (IH previous)) _).
  have step : M*s i+(B+2*M*(r-s i)) = B+2*M*(r-s i.+1).
    rewrite halves; field; by rewrite ?pnatr_eq0.
  by rewrite step.
move=> i x inside; apply: le_trans (prefix i x inside) _.
rewrite lerD2l.
have coefficient0 : 0 <= 2*M by rewrite mulr_ge0 ?ler0n.
have smaller : r-s i <= r by rewrite lerBlDr lerDl; exact: ltW (s_positive i).
exact: (@ler_wpM2l R (2*M) coefficient0 _ _ smaller).
Qed.

Theorem mk2_10_13_comparison_dyadic_scale_choice (rho : R) :
  0 < r -> 0 < rho -> rho <= r/4 -> exists i, s i/8 < rho <= s i/4.
Proof.
move=> r0 rho0 le_r.
have base0 : 0 < r/4 by rewrite divr_gt0 ?ltr0n.
have normalized0 : 0 < rho/(r/4) := divr_gt0 rho0 base0.
have le_one : rho/(r/4) <= ((2^0)%N)%:R^-1.
  by rewrite expn0 invr1 ler_pdivrMr // mul1r.
have [i [_ below above]] := @dyadic_scale_bracket R 0 (rho/(r/4)) normalized0 le_one.
have side j : (((2^j)%N)%:R^-1 : R)*(r/4) = s j/4.
  by rewrite natrX -exprVn mulrA.
rewrite ltr_pdivlMr // side in below.
rewrite ler_pdivrMr // side in above.
have half_scale : s i.+1/4 = s i/8.
  rewrite exprS; field; by rewrite ?pnatr_eq0.
exists i; by rewrite -half_scale below above.
Qed.

End ComparisonDyadicRemainder.
