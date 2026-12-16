(** Menne (2012), proof of 5.7(1), p. 30.
    A natural-multiplicity fibre with total at most
    Q has total Q or at most Q-1. Thus the nullity
    assertion reduces to the non-natural-density
    exception and the geometric upper bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets finmap reals constructive_ereal topology.
From Federer Require Import MappingMultiplicity NonnegativeSum
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic.
From Menne2012 Require Import NaturalFibreMultiplicity GoodFibreMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibrePartitionFromBound.
Variables (R : realType) (X Y : choiceType).
Variables (p : X -> Y) (A natural_density : set X) (density : X -> nat).
Variables (B : set Y) (Q : nat).
Local Notation count := (@menne_natural_fibre_sum R X Y p A density).
Local Notation full :=
  (@menne_full_fibre_set R X Y p A natural_density density B Q).
Local Notation short :=
  (@menne_short_fibre_set R X Y p A natural_density density B Q).

Lemma menne_natural_fibre_sum_gap y :
  (0 < Q)%N -> (count y < (Q%:R : R)%:E)%E ->
  (count y <= (Q.-1%:R : R)%:E)%E.
Proof.
move=> positive_Q below_Q.
apply: nonnegative_sum_least=> I subset_I.
have strict := le_lt_trans
  (@nonnegative_sum_upper R X (mapping_fibre p A y) (fun x => (density x)%:R%:E) I subset_I) below_Q.
rewrite sumEFin in strict *.
have sumE : \sum_(x <- I) ((density x)%:R : R) =
    ((\sum_(x <- I) density x)%N)%:R.
  by rewrite natr_sum.
rewrite sumE lte_fin ltr_nat in strict.
rewrite sumE lee_fin ler_nat.
by move: strict; case: Q positive_Q=> [|q] // _; rewrite ltnS.
Qed.

Theorem menne_good_fibre_partition_null (lambda : set Y -> \bar R) :
  is_measure lambda -> (0 < Q)%N ->
  lambda (p @` (A `\` natural_density)) = 0%E ->
  measure_almost_everywhere_on lambda B [set y | (count y <= (Q%:R : R)%:E)%E] ->
  lambda (B `\` (full `|` short)) = 0%E.
Proof.
move=> measure_lambda positive_Q exceptions_null count_bound.
have null_union := measure_null_union measure_lambda exceptions_null count_bound.
apply: (measure_null_subset measure_lambda _ null_union).
move=> y [in_B outside].
case: (pselect ((p @` (A `\` natural_density)) y))=> hy; first by left.
have natural_fibre : @menne_fibre_all_natural X Y p A natural_density y.
  by rewrite menne_fibre_all_naturalE.
right; split; first exact: in_B.
move=> bounded; apply: outside.
case: (eqVneq (count y) ((Q%:R : R)%:E))=> [exact_Q|strict_Q].
- by left; split=> //; split.
- right; split; first exact: in_B.
  split; first exact: natural_fibre.
  apply: menne_natural_fibre_sum_gap positive_Q _.
  by rewrite lt_def eq_sym strict_Q bounded.
Qed.

End FibrePartitionFromBound.
