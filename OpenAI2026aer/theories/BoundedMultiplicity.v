(** OpenAI (2026), Corollary 2.8. Summation over a finite
    family of measurable sets with bounded multiplicity.
    See blueprint eq:lt:weighted-scalar. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp cardinality classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralComparison MeasureFiniteCharacteristicIntegral
  PartialExtendedOrderLoci RealMetricBackground CharacteristicFunctionUP
  CharacteristicFunctionSealed FiniteCoverMeasureBounds FiniteSetEnumerationSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope card_scope.

Section BoundedMultiplicity.
Variables (R : realType) (X J : choiceType) (S : set J) (A : J -> set X).
Local Notation F := (fset_set S).
Local Notation line := (real_line_metric R).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation hit x := (S `&` [set i | A i x]).
Hypothesis fs : finite_set S.

(** Source for [aer_overlap_count]: blueprint eq:lt:weighted-scalar.
    The integral of the sum of the characteristic functions
    will give the sum of the measures. *)
Lemma aer_overlap_count x :
  \sum_(i <- F) chi (A i) x = (#|` fset_set (hit x)|)%:R.
Proof.
have ft : finite_set (hit x) by apply: (sub_finite_set _ fs)=> i [si _].
pose G := fset_set (hit x).
have sub : {subset G <= F}.
  move=> i; rewrite /G !in_fset_set //.
  by move/set_mem=> [si _]; exact: mem_set.
transitivity (\sum_(i <- (G ++ (F `\` G)%fset)) chi (A i) x).
- exact: perm_big (finite_set_enumeration_split sub).
rewrite big_cat.
have zero : \sum_(i <- (F `\` G)%fset) chi (A i) x = 0.
  apply: big1_seq=> i.
  rewrite /= in_fsetD=> /andP[ng fi].
  apply: (characteristic_off_set (@CharacteristicFunction.laws R X (A i))).
  move=> ax; apply/negP: ng; rewrite /G in_fset_set //.
  rewrite negbK; apply: mem_set; split=> //.
  by move: fi; rewrite in_fset_set //; exact: set_mem.
rewrite zero Monoid.mulm1.
transitivity (\sum_(i <- G) (1:R)).
- apply: eq_big_seq=> i gi.
  apply: (characteristic_on_set (@CharacteristicFunction.laws R X (A i))).
  by move: gi; rewrite /G in_fset_set //; move/set_mem=> [_ ax].
by rewrite big_const_seq iter_addr_0.
Qed.
Variables (mu : set X -> \bar R) (T : set X).
Hypothesis mm : is_measure mu.

(** Source for [aer_finite_subcover_bound]: blueprint
    eq:lt:weighted-scalar. Sum over the selected centres. *)
Lemma aer_finite_subcover_bound :
  (forall x, T x -> exists i, S i /\ A i x) ->
  (mu T <= \sum_(i <- F) mu (A i))%E.
Proof.
move=> cover; rewrite big_seq_fsetE.
apply: (measure_finite_indexed_cover mm)=> x tx.
have [i [si ai]] := cover _ tx.
have fi : i \in F by rewrite in_fset_set //; exact: mem_set.
by exists (@FSetSub _ F i fi).
Qed.

(** Source for [aer_overlap_measure_bound]: blueprint
    eq:lt:weighted-scalar. A point belongs to at most K
    enlarged balls. Infinite masses are allowed. *)
Theorem aer_overlap_measure_bound (K : R) :
  measure_measurable mu T -> 0 < K ->
  (forall i, S i -> A i `<=` T) ->
  (forall i, S i -> measure_measurable mu (A i)) ->
  (forall x, ((#|` fset_set (hit x)|)%:R : R) <= K) ->
  (\sum_(i <- F) mu (A i) <= K%:E * mu T)%E.
Proof.
move=> mt kp sub meas overlap.
have inside i : i \in F -> S i by rewrite in_fset_set //; exact: set_mem.
have sum := @measure_finite_positive_characteristic_integral R X J mu mm F A
  (fun i => (chi (A i) : X -> line)) (fun _ => 1)
  (fun i _ => @CharacteristicFunction.laws R X (A i))
  (fun i fi => meas _ (inside _ fi)) (fun _ _ => ltr01).
have whole := @measure_positive_characteristic_integral R X mu mm T
  (chi T) K (@CharacteristicFunction.laws R X T) mt kp.
have eq : (\sum_(i <- F) (1:R)%:E * mu (A i) = \sum_(i <- F) mu (A i))%E.
  by apply: eq_bigr=> i _; rewrite mul1e.
rewrite eq in sum.
apply: (measure_integral_monotone mm sum whole).
apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
pose w := \sum_(i <- F) 1 * chi (A i) x.
exists w%:E,(K*chi T x)%:E; split; first by exists w.
split; first by exists (K*chi T x).
rewrite lee_fin /w.
case: (pselect (T x))=> tx.
- rewrite (characteristic_on_set (@CharacteristicFunction.laws R X T) tx) mulr1.
  apply: (le_trans _ (overlap x)); rewrite -aer_overlap_count.
  by apply: ler_sum=> i _; rewrite mul1r.
rewrite (characteristic_off_set (@CharacteristicFunction.laws R X T) tx) mulr0.
rewrite le_eqVlt; apply/orP; left; apply/eqP; apply: big1_seq=> i /andP[_ fi].
have no ax := tx (sub _ (inside _ fi) _ ax).
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X (A i)) no) mulr0.
Qed.
End BoundedMultiplicity.
