(** Menne (2010), proof of Lemma 3.6, pp. 381–382.
    Extract a finite subsum witnessing the strict initial
    lower bound. Keep finite lower estimates so that the
    comparison with the open-ball mass is real-valued. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal.
From Federer Require Import NonnegativeSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerDensitySelection.
Variables (R : realType) (X : choiceType) (A : set X) (density : X -> \bar R).

Theorem menne_3_6_select_finite_lower_densities (c : R) :
  0 <= c -> (forall x, A x -> (0 <= density x)%E) ->
  (c%:E < nonnegative_sum A density)%E ->
  exists F : {fset X}, exists b : F -> R,
    (forall x, x \in F -> A x) /\
    (forall i : F, 0 <= b i /\ ((b i)%:E <= density (val i))%E) /\
    c < \sum_(i : F) b i.
Proof.
move=> c0 positive lower.
have [F [F_A witness]] : exists F : {fset X},
    (forall x, x \in F -> A x) /\ (c%:E < \sum_(x <- F) density x)%E.
  apply: contrapT=> no_witness.
  have limit : (nonnegative_sum A density <= c%:E)%E.
    apply: nonnegative_sum_least=> F sub.
    rewrite leNgt; apply/negP=> exceeds.
    by apply: no_witness; exists F; split.
  by move: (lt_le_trans lower limit); rewrite ltxx.
exists F.
case: (pselect (exists i : F, density (val i) = +oo%E))=> [[j infinite]|all_finite].
- pose b (i : F) := if i == j then c+1 else 0.
  exists b; split; first exact: F_A.
  split.
  + move=> i; rewrite /b; case: eqP=> [->|_].
    * by rewrite infinite leey; split=> //; exact: addr_ge0 c0 ler01.
    * by split=> //; exact: positive _ (F_A _ (valP i)).
  suff -> : \sum_(i : F) b i = c+1 by rewrite ltrDl ltr01.
  by rewrite /b -big_mkcond big_pred1_eq.
- pose b (i : F) := fine (density (val i)).
  have finite (i : F) : density (val i) \is a fin_num.
    rewrite (@ge0_fin_numE R _ (positive _ (F_A _ (valP i)))).
    rewrite lt_neqAle leey andbT; apply/eqP=> infinity.
    by apply: all_finite; exists i.
  have value i : (b i)%:E = density (val i) := fineK (finite i).
  exists b; split; first exact: F_A.
  split.
  + move=> i; split; last by rewrite value.
    by rewrite -lee_fin value; exact: positive _ (F_A _ (valP i)).
  rewrite big_seq_fsetE in witness.
  have sum_value : (\sum_(i : F) density (val i))%E = (\sum_(i : F) b i)%:E.
    rewrite -sumEFin; by apply: eq_bigr=> i _; rewrite value.
  by move: witness; rewrite sum_value lte_fin.
Qed.

End MultilayerDensitySelection.

Section MultilayerCardinalityReduction.
Variables (R : realType) (X : choiceType) (F : {fset X}) (b : X -> R).

(** In 3.6 the lower density bound from 3.4 lets the proof retain
    at most Q centres. If more centres are available, Q of them
    already cross the lower comparison coefficient. *)
Lemma menne_3_6_reduce_number_of_centres (Q : nat) (h c : R) :
  (forall x, x \in F -> h <= b x) -> c < h*Q%:R ->
  c < \sum_(x <- F) b x ->
  exists G : {fset X}, (G `<=` F)%fset /\ (#|` G | <= Q)%N /\ c < \sum_(x <- G) b x.
Proof.
move=> lower sufficient original.
case: (leqP #|`F| Q)=> [few|many].
  by exists F; split; [exact: fsubset_refl|split].
pose G : {fset X} := seq_fset tt (take Q F).
have G_F : (G `<=` F)%fset.
  by apply/fsubsetP=> x; rewrite /G seq_fsetE; exact: mem_take.
have size_G : #|` G | = Q.
  have unique_take : uniq (take Q F) := take_uniq Q (fset_uniq F).
  by rewrite /G size_seq_fset (undup_id unique_take) size_takel //; exact: ltnW many.
exists G; split=> //; rewrite size_G leqnn; split=> //.
have compare : \sum_(x <- G) h <= \sum_(x <- G) b x.
  by rewrite !big_seq; apply: ler_sum=> x Gx; exact: lower x (fsubsetP G_F _ Gx).
have const_sum : \sum_(x <- G) h = h*Q%:R.
  rewrite big_const_seq count_predT size_G iter_addr_0.
  exact (esym (@mulr_natr R h Q)).
rewrite const_sum in compare.
exact: lt_le_trans sufficient compare.
Qed.

End MultilayerCardinalityReduction.
