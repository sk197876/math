(** OpenAI (2026), Lemma 6.3. Counting visits to the same grid. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridReturns.


Variables (T : finType) (f : nat -> T).
Local Open Scope nat_scope.

(** Source for [aer_grid_returns]: blueprint pk:completion.
    Count the witnesses with grid t among the r consecutive
    witnesses starting at i. *)
Fixpoint aer_grid_returns (t : T) (i r : nat) : nat :=
  if r is k.+1 then
    (if t == f i then 1 else 0) + aer_grid_returns t i.+1 k
  else 0.

(** Source for [aer_grid_returns_sum]: blueprint pk:completion. *)
Lemma aer_grid_returns_sum (i r : nat) :
    \sum_(t : T) aer_grid_returns t i r = r.
Proof.
elim: r i=> [i|r ih i]; first by rewrite big1.
rewrite /= big_split ih.
have one : \sum_(t : T) (if t == f i then 1 else 0) = 1.
  by rewrite -big_mkcond big_pred1_eq.
rewrite one; change (1+r = r.+1); by rewrite add1n.
Qed.

(** Source for [aer_grid_frequent]: blueprint pk:completion.
    Keep one grid visited at least n plus one times. *)
Lemma aer_grid_frequent (n r : nat) :
    #|T|* n < r -> exists t, n < aer_grid_returns t 0 r.
Proof.
move=> many; apply: contrapT=> bad.
have le t : aer_grid_returns t 0 r <= n.
  rewrite leqNgt; apply/negP=> h; exact (bad (ex_intro _ t h)).
have total : \sum_(t : T) aer_grid_returns t 0 r <= \sum_(t : T) n.
  by apply: leq_sum=> t _; exact (le t).
by rewrite aer_grid_returns_sum sum_nat_const in total; rewrite ltnNge total in many.
Qed.
End GridReturns.
