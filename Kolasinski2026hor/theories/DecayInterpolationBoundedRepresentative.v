(** Kolasiński, Lemma 9.22. A scalar interpolation input on
    a finite-radius ball admits a globally bounded Lipschitz
    representative with the same bound on its Lipschitz constant.
    This supplies the bounded representative used at the
    two-dimensional endpoint of Menne 6.3. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm CoveringFamilyUP.
From GT2001 Require Import SobolevLipschitzExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInterpolationBoundedRepresentative.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variables (a : X) (r C : R) (u : X -> R).
Local Notation U := (@metric_open_ball R X a r).

Theorem mk2_9_22_bounded_lipschitz_representative :
  0 < r -> 0 <= C -> (forall x y, U x -> U y -> `|u x-u y| <= C*N (x-y)) ->
  exists v : X -> R, (forall x, U x -> v x=u x) /\ (forall x, `|v x| <= `|u a|+C*r) /\
    forall x y, `|v x-v y| <= C*N (x-y).
Proof.
move=> r0 C0 lips.
have aU : U a by rewrite /metric_open_ball /mkset mdistxx.
have cap : 0 <= `|u a|+C*r := addr_ge0 (normr_ge0 _) (mulr_ge0 C0 (ltW r0)).
apply: (@gt_7_18_bounded_coefficient_extension R m (U : set X) u (`|u a|+C*r) C cap C0 _ lips).
move=> x Ux.
have radius : N (x-a) <= r.
  rewrite -inner_metric_distanceE metric_sym.
  exact: ltW Ux.
have triangle := ler_normD (u x-u a) (u a).
rewrite subrK in triangle.
apply: le_trans triangle _; rewrite addrC lerD2l.
exact: le_trans (lips x a Ux aU) (ler_wpM2l C0 radius).
Qed.

End DecayInterpolationBoundedRepresentative.
