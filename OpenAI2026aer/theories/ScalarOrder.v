(** OpenAI (2026), Lemma 2.7. Order the scalar projections,
    allowing repetitions. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets functions reals ring lra.
From Federer Require Import CubicalRetractionChambers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarOrder.
Variables (R : realType) (Q : nat).
Local Notation lineQ := ('I_Q -> R)%type.

(** Source for [aer_ordered_list]: blueprint lt:config,
    ordered coordinate lists. The permutation sends the
    index of each entry to its rank. *)
Definition aer_ordered_list (a b : lineQ) :=
  (exists p : 'S_Q, forall j, a j = b (p j)) /\
  (forall i j : 'I_Q, (i <= j)%N -> b i <= b j).

(** Source for [aer_order_exists]: blueprint lt:config.
    Use the finite sorting lemma of the cubical retraction
    argument for Federer (1969), 4.2.6. *)
Lemma aer_order_exists (a : lineQ) : exists b, aer_ordered_list a b.
Proof.
have [b [p [eq mono]]] := cubical_sort_permutation a.
by exists b; split=> //; exists p.
Qed.

(** Source for [aer_order_sum]: blueprint lt:config,
    eq:lt:multiplier-oscillation. A change of order leaves
    the sum of the tests unchanged. *)
Lemma aer_order_sum (a b : lineQ) (f : R -> R) :
  aer_ordered_list a b -> \sum_j f (a j) = \sum_j f (b j).
Proof.
move=> [[p eq] _].
rewrite [RHS](reindex_inj (@perm_inj _ p)).
by apply: eq_bigr=> j _; rewrite eq.
Qed.

(** Source for [aer_order_match]: blueprint lt:config.
    Use the two orderings to match the original entries. *)
Lemma aer_order_match (a b c d : lineQ) (e : R) :
  aer_ordered_list a b -> aer_ordered_list c d ->
  (forall j, `|b j-d j| <= e) ->
  exists p : 'S_Q, forall j, `|a j-c (p j)| <= e.
Proof.
move=> [[u first] _] [[v second] _] good.
by exists (u*v^-1)%g=> j; rewrite first second permM permKV.
Qed.
(** Source for [aer_halfline]: blueprint lt:config,
    one-sided tests at the quantiles. No monotonicity on
    the transition interval is required. *)
Definition aer_halfline (f : R -> R) (t w : R) :=
  [ /\ (forall x, 0 <= f x <= 1),
    (forall x, x <= t -> f x = 1) & (forall x, t+w <= x -> f x = 0) ].

(** Source for [aer_order_gap]: blueprint lt:config,
    comparison at the levels halfway between successive
    multiples of the reciprocal of Q. *)
Lemma aer_order_gap (a b c d : lineQ) (j : 'I_Q) (f : R -> R) (t w : R) :
  aer_ordered_list a b -> aer_ordered_list c d -> aer_halfline f t w ->
  b j <= t -> t+w <= d j -> 1 + \sum_i f (c i) <= \sum_i f (a i).
Proof.
move=> ab cd [bd lo hi] bj dj.
rewrite (aer_order_sum f ab) (aer_order_sum f cd) (bigD1 j) //=.
rewrite [X in _ <= X](bigD1 j) //=.
rewrite (lo _ bj) (hi _ dj) add0r lerD2l.
apply: ler_sum=> i _; case: (leqP i j)=> ij.
- by rewrite (lo _ (le_trans (ab.2 i j ij) bj)); exact (andP (bd _)).2.
by rewrite (hi _ (le_trans dj (cd.2 j i (ltnW ij)))); exact (andP (bd _)).1.
Qed.
End ScalarOrder.
