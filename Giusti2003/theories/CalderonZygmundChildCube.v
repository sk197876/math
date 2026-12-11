(** Giusti (2003), Theorem 2.10 and Lemma 2.3, pp. 54 and 59.
    A valid stopped dyadic cell is another cube in the same coordinates,
    with its lower corner and side specified by the dyadic index. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric.
From Giusti2003 Require Import CalderonZygmundCubes.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChildCube.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Variables (corner : R_n R n) (side : R).
Local Notation w := (giusti_calderon_zygmund_side side).

Definition giusti_2_10_child_corner (k : nat) (i : I) : R_n R n :=
  [ffun j => corner j + (i j)%:R*w k].

Lemma giusti_2_10_child_cube_domain (k : nat) (i : I) :
  (forall j, (i j < 2^k)%N) ->
  giusti_calderon_zygmund_cube corner side k i =
    giusti_calderon_zygmund_domain (giusti_2_10_child_corner k i) (w k).
Proof.
move=> hi.
have hRight j : corner j+(i j).+1%:R*w k =
    giusti_2_10_child_corner k i j + w k.
  rewrite /giusti_2_10_child_corner ffunE -[in ((i j).+1%:R : R)]addn1 natrD mulrDl mul1r.
  ring.
have hLeft j : giusti_2_10_child_corner k i j = corner j+(i j)%:R*w k
  by rewrite /giusti_2_10_child_corner ffunE.
apply/seteqP; split=> x.
- move=> [_ hX] j; rewrite -(hRight j) (hLeft j).
  exact: hX j.
move=> hX; split=> // j; rewrite -(hLeft j) (hRight j).
exact: hX j.
Qed.
End ChildCube.
