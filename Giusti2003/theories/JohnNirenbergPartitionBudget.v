(** Giusti (2003), Lemma 2.3, (2.28) and (2.34), pp. 58–59.
    The supremum of finite disjoint partition costs on a parent
    dominates the sum of the corresponding suprema on disjoint children. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ExtendedRealBounds NonnegativeSum CurveVariationUP
  RealPower RealPowerContinuity ExtendedRealOrderTopology.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PartitionBudget.
Variables (R : realType) (X : Type) (I : eqType).
Variable cell : I -> set X.
Variable cost : I -> R.

Definition giusti_jn_disjoint_cells (i j : I) :=
  asbool (forall x, cell i x -> cell j x -> False).

Definition giusti_jn_admissible_cells (A : set X) (s : seq I) :=
  (forall i, i \in s -> cell i `<=` A) /\ pairwise giusti_jn_disjoint_cells s.

Definition giusti_jn_partition_values (A : set X) : set (\bar R) :=
  [set b | exists s, giusti_jn_admissible_cells A s /\ b = (\sum_(i <- s) cost i)%:E].

Definition giusti_jn_partition_budget (A : set X) :=
  extended_real_sup (giusti_jn_partition_values A).
Local Notation P := giusti_jn_partition_budget.

Lemma giusti_jn_no_cells (A : set X) : giusti_jn_admissible_cells A [::].
Proof. by split=> // i; rewrite in_nil. Qed.

Lemma giusti_2_3_partition_budget_nonnegative (A : set X) : (0 <= P A)%E.
Proof.
apply: extended_real_sup_upper.
exists [::]; by rewrite big_nil; split=> //; exact: giusti_jn_no_cells.
Qed.

Lemma giusti_2_3_partition_budget_singleton (A : set X) (i : I) :
  cell i `<=` A -> ((cost i)%:E <= P A)%E.
Proof.
move=> hi; apply: extended_real_sup_upper.
exists [::i]; split; last by rewrite big_seq1.
split=> // j; by rewrite inE=> /eqP ->.
Qed.

Lemma giusti_jn_partition_budget_mono (A B : set X) :
  A `<=` B -> (P A <= P B)%E.
Proof.
move=> hAB; apply: extended_real_sup_least=> b [s [[hSub hD] ->]].
apply: extended_real_sup_upper; exists s; split=> //.
split=> // i hi x hx.
exact: hAB x (hSub i hi x hx).
Qed.

Lemma giusti_jn_admissible_cells_cat (A B : set X) (s t : seq I) :
  (forall x, A x -> B x -> False) ->
  giusti_jn_admissible_cells A s -> giusti_jn_admissible_cells B t ->
  giusti_jn_admissible_cells (A `|` B) (s++t).
Proof.
move=> hD [hA hs] [hB ht]; split.
- move=> i; rewrite mem_cat=> /orP [hi|hi] x hx.
  + left; exact: hA i hi x hx.
  right; exact: hB i hi x hx.
rewrite pairwise_cat hs ht !andbT.
apply/allrelP=> i j hi hj; apply/asboolP=> x hx hy.
exact: (@hD x (@hA i hi x hx) (@hB j hj x hy)).
Qed.

Lemma giusti_2_3_binary_partition_budgets (A B : set X) :
  (forall x, A x -> B x -> False) ->
  (P A+P B <= P (A `|` B))%E.
Proof.
move=> hD; apply: extended_sup_sum_bound.
- exists 0%E, [::]; by rewrite big_nil; split=> //; exact: giusti_jn_no_cells.
- exists 0%E, [::]; by rewrite big_nil; split=> //; exact: giusti_jn_no_cells.
- by move=> _ [s [_ ->]]; exists (\sum_(i <- s) cost i).
- by move=> _ [s [_ ->]]; exists (\sum_(i <- s) cost i).
move=> _ _ [s [hs ->]] [t [ht ->]].
rewrite -EFinD -big_cat.
apply: extended_real_sup_upper.
exists (s++t); split=> //.
exact: giusti_jn_admissible_cells_cat hD hs ht.
Qed.

Section Children.
Variable J : choiceType.
Variable children : J -> set X.
Variable selected : set J.
Variable domain : set X.
Hypotheses (hWithin : forall i, selected i -> children i `<=` domain)
  (hSeparate : forall i j x, selected i -> selected j ->
    children i x -> children j x -> i = j).

Lemma giusti_2_3_finite_partition_budgets (s : seq J) :
  uniq s -> (forall i, i \in s -> selected i) ->
  (\sum_(i <- s) P (children i) <= P (\bigcup_(i in [set j | j \in s]) children i))%E.
Proof.
elim: s=> [|i s IH].
- move=> _ _; rewrite big_nil.
  exact: giusti_2_3_partition_budget_nonnegative.
rewrite /= => /andP [hNot hUniq] hSel.
pose U := \bigcup_(j in [set z | z \in s]) children j.
have e : (\bigcup_(j in [set z | z \in i::s]) children j) = children i `|` U.
  apply/seteqP; split=> x.
  - move=> [j]; rewrite /= in_cons=> /orP [/eqP ->|hj] hx.
    + by left.
    right; by exists j.
  move=> [hi|[j hj hx]].
  - exists i=> //; by rewrite /= in_cons eqxx.
  exists j=> //; by rewrite /= in_cons hj orbT.
have hDisj x : children i x -> U x -> False.
  move=> hi [j hj hx].
  have hiSel := hSel i ltac:(by rewrite in_cons eqxx).
  have hjSel := hSel j ltac:(by rewrite in_cons hj orbT).
  have e' := @hSeparate i j x hiSel hjSel hi hx.
  by move: hNot; rewrite e' hj.
have hTail := IH hUniq (fun j hj => hSel j ltac:(by rewrite in_cons hj orbT)).
rewrite big_cons e.
apply: le_trans (leeD (lexx _) hTail) _.
exact: giusti_2_3_binary_partition_budgets hDisj.
Qed.

Theorem giusti_2_3_child_partition_budgets :
  (nonnegative_sum selected (fun i => P (children i)) <= P domain)%E.
Proof.
apply: nonnegative_sum_least=> s hs.
apply: le_trans (@giusti_2_3_finite_partition_budgets (s : seq J) (fset_uniq s) hs) _.
apply: giusti_jn_partition_budget_mono=> x [i hi hX].
exact: (@hWithin i (hs i hi) x hX).
Qed.
End Children.
End PartitionBudget.

Section PartitionPower.
Variables (R : realType) (X : Type) (I : eqType).
Variables (cell : I -> set X) (cost : I -> R) (root : set X) (p : R).
Hypothesis hp : 0 < p.
Local Notation P := (giusti_jn_partition_budget cell cost).
Hypothesis hRoot : (P root < +oo)%E.

Definition giusti_jn_partition_seminorm (A : set X) : R :=
  real_power (fine (P A)) p^-1.
Local Notation K := giusti_jn_partition_seminorm.

Lemma giusti_2_3_partition_seminorm_nonnegative (A : set X) : 0 <= K A.
Proof. exact: real_power_nonnegative. Qed.

Lemma giusti_2_3_partition_seminorm_power (A : set X) :
  A `<=` root -> (real_power (K A) p)%:E = P A.
Proof.
move=> hA.
have h0 := @giusti_2_3_partition_budget_nonnegative R X I cell cost A.
have hFinite : P A \is a fin_num.
  rewrite ge0_fin_numE //.
  exact: le_lt_trans (giusti_jn_partition_budget_mono cell cost hA) hRoot.
by rewrite /giusti_jn_partition_seminorm real_power_inverse_power ?fine_ge0 // fineK.
Qed.

Lemma giusti_2_3_partition_seminorm_singleton (A : set X) (i : I) :
  A `<=` root -> cell i `<=` A -> cost i <= real_power (K A) p.
Proof.
move=> hA hi; rewrite -lee_fin (giusti_2_3_partition_seminorm_power hA).
exact: (@giusti_2_3_partition_budget_singleton R X I cell cost A i hi).
Qed.

Theorem giusti_2_3_child_partition_seminorms (J : choiceType)
    (children : J -> set X) (selected : set J) (domain : set X) :
  domain `<=` root ->
  (forall i, selected i -> children i `<=` domain) ->
  (forall i j x, selected i -> selected j -> children i x -> children j x -> i = j) ->
  (nonnegative_sum selected (fun i => (real_power (K (children i)) p)%:E) <=
    (real_power (K domain) p)%:E)%E.
Proof.
move=> hA hChild hSeparate.
rewrite (giusti_2_3_partition_seminorm_power hA).
apply: le_trans (@giusti_2_3_child_partition_budgets R X I cell cost J children
  selected domain hChild hSeparate).
apply: nonnegative_sum_mono=> i hi.
have hRootChild : children i `<=` root := fun x hx => hA x (hChild i hi x hx).
by rewrite (giusti_2_3_partition_seminorm_power hRootChild).
Qed.
End PartitionPower.
