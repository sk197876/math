(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    Addition of the masses of the cells. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import TopologicalBorel BorelFamilyBasic MeasureFiniteAdditivity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StoppingMass.
Variables (R : realType) (X : choiceType) (I : finType).
Variables (mu : set X -> \bar R) (A : I -> set X).
Hypothesis mm : is_measure mu.

(** Source for [cz_cell_mass]: blueprint lem:split, eq:split:sum.
    The finite upper bound makes it possible to use real weights. *)
Lemma cz_cell_mass (M : R) (B : set X) :
  (mu B <= M%:E)%E ->
  mu B = (fine (mu B))%:E /\ 0 <= fine (mu B) <= M.
Proof.
move=> high.
have low := measure_nonnegative mm B.
have fin : mu B \is a fin_num by rewrite ge0_fin_numE //; exact: (le_lt_trans high (ltry _)).
split; first exact (esym (fineK fin)).
by rewrite -!lee_fin (fineK fin) high low.
Qed.

(** Source for [cz_cell_mass_sum]: blueprint lem:split,
    eq:split:sum. Use additivity on the cells, which may be
    empty, and keep the original finite indexing. *)
Lemma cz_cell_mass_sum (K : set X) (w : I -> R) :
  (forall i, measure_measurable mu (A i)) ->
  (forall i j x, A i x -> A j x -> i = j) ->
  (\bigcup_i A i) = K ->
  (forall i, mu (A i) = (w i)%:E) ->
  mu K = (\sum_i w i)%:E.
Proof.
move=> ma uniq cov weight.
pose F := [fset i in enum I]%fset.
have dis i j : i \in F -> j \in F -> i != j -> forall x, A i x -> A j x -> False.
  by move=> _ _ /eqP ne x ax bx; apply: ne; exact: (uniq _ _ x ax bx).
have add := @measure_finite_disjoint_additivity R X I mu mm A F (fun i _ => ma i) dis.
have allF : [set` F] = setT.
  by apply/seteqP; split=> // i _; rewrite /F /= in_fset mem_enum.
have perm : perm_eq (F : seq I) (enum I).
  apply: uniq_perm; [exact: fset_uniq | exact: enum_uniq |].
  by move=> i; rewrite /F in_fset.
rewrite allF cov (perm_big _ perm) big_enum in add.
by rewrite add -sumEFin; apply: eq_bigr=> i _; exact: weight.
Qed.

End StoppingMass.
