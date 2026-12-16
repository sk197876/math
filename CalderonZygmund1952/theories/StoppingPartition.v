(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    Borel cells indexed by the original finite cover. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import TopologicalBorel BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StoppingPartition.
Variables (X : topologicalType) (I : finType).
Variables (K : set X) (F : I -> set X).

(** Source for [cz_stopping_partition]: blueprint lem:split,
    eq:split:mean and eq:split:sum. Assign a point of K to
    the first member of the cover containing it. *)
Theorem cz_stopping_partition :
  borel_set K -> (forall i, borel_set (F i)) -> K `<=` \bigcup_i F i ->
  exists A : I -> set X,
    [ /\ forall i, borel_set (A i), forall i, A i `<=` F i,
         forall i j x, A i x -> A j x -> i = j &
         (\bigcup_i A i) = K ].
Proof.
move=> bk bf cov.
pose u (i : I) := nat_of_ord (enum_rank i).
pose P i := [set j | (u j < u i)%N].
pose G i := \bigcup_(j in P i) F j.
pose A i := K `&` (F i `\` G i).
exists A; split.
- move=> i; apply: (borel_family_binary_intersection (borel_sets_family X) bk).
  apply: borel_set_difference (bf i) _.
  apply: (borel_set_countable_union (finite_set_countable (@finite_finset I (P i)))).
  by move=> j _.
- by move=> i x [_ [fi _]].
- move=> i j x [_ [fi ni]] [_ [fj nj]].
  case: (ltngtP (u i) (u j))=> cmp.
  + by exfalso; apply: nj; exists i.
  + by exfalso; apply: ni; exists j.
  by apply: enum_rank_inj; exact: val_inj cmp.
apply/seteqP; split=> x; first by move=> [i _ [kx _]].
move=> kx; have [i _ fi] := cov x kx.
pose f : pred I := fun j => asbool (F j x).
have fx : f i by apply/asboolP.
have [j fj least] := @arg_minnP I i f u fx.
exists j=> //; split=> //; split; first by move/asboolP: fj.
move=> [k lt fk].
have hk : f k by apply/asboolP.
by move: lt; rewrite /P /= ltnNge (least k hk).
Qed.

End StoppingPartition.
