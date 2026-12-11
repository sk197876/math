(** Giusti (2003), Lemma 2.3, (2.28), p. 58.
    A finite disjoint family inherits the cost bound of any countable
    covering partition extending it, since every cell cost is nonnegative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import ExtendedRealBounds NonnegativeSum MeasureAlmostUP.
From Giusti2003 Require Import JohnNirenbergPartitionBudget.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Extension.
Variables (R : realType) (X : choiceType) (I : choiceType).
Variables (cell : I -> set X) (cost : I -> R) (root : set X).
Variable mu : set X -> \bar R.
Hypothesis hNonempty : forall i, exists x, cell i x.

Lemma giusti_2_3_disjoint_family_uniq (s : seq I) :
  pairwise (giusti_jn_disjoint_cells cell) s -> uniq s.
Proof.
elim: s=> [|i s IH] //= /andP [hAll hD].
rewrite IH // andbT; apply/negP=> hi.
have [x hx] := hNonempty i.
have /asboolP h := allP hAll i hi.
exact: (h x hx hx).
Qed.

Theorem giusti_2_3_bound_from_covering_partitions (U : R) :
  (forall D : set I, countable D ->
    (forall i, D i -> cell i `<=` root) ->
    (forall i j x, D i -> D j -> cell i x -> cell j x -> i = j) ->
    measure_almost_everywhere mu [set x | root x -> (\bigcup_(i in D) cell i) x] ->
    (nonnegative_sum D (fun i => (cost i)%:E) <= U%:E)%E) ->
  (forall s : seq I, giusti_jn_admissible_cells cell root s ->
    exists D : set I, countable D /\ (forall i, i \in s -> D i) /\
      (forall i, D i -> cell i `<=` root) /\
      (forall i j x, D i -> D j -> cell i x -> cell j x -> i = j) /\
      measure_almost_everywhere mu [set x | root x -> (\bigcup_(i in D) cell i) x]) ->
  (giusti_jn_partition_budget cell cost root <= U%:E)%E.
Proof.
move=> hBound hExtend; apply: extended_real_sup_least=> b [s [hs ->]].
have [D [hCount [hS [hWithin [hDisj hCover]]]]] := hExtend s hs.
apply: le_trans _ (hBound D hCount hWithin hDisj hCover).
have hUniq := giusti_2_3_disjoint_family_uniq hs.2.
pose F := seq_fset tt s.
have hPerm : perm_eq s (F : seq I).
  apply: uniq_perm.
  - exact: hUniq.
  - exact: fset_uniq F.
  by move=> i; rewrite /F seq_fsetE.
have e : (\sum_(i <- s) cost i)%:E = \sum_(i <- F) (cost i)%:E.
  rewrite sumEFin.
  congr (_%:E).
  exact: (perm_big (r1:=s) (F : seq I) (P:=xpredT) (F:=cost) hPerm).
rewrite e.
exact: (@nonnegative_sum_upper R I D (fun i => (cost i)%:E) F (fun i hi => hS i ltac:(by move: hi; rewrite /F seq_fsetE))).
Qed.
End Extension.
