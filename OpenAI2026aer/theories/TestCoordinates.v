(** OpenAI (2026), Lemma 2.5. Separate the coordinates
    of the value and the first derivatives of a test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import RealNormUP PartialLinearMap HahnBanach.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestCoordinates.
Variables (R : realType) (W : lmodType R) (I : finType).
Local Notation T := (GRing.Lmodule.clone R (I -> W) _).

(** Source for [aer_test_coordinate]: blueprint eq:lt:gradient-equation.
    The vector has only its ith coordinate possibly nonzero. *)
Definition aer_test_coordinate (i : I) (w : W) : T :=
  fun j => if j == i then w else 0.

(** Source for [aer_test_coordinate_linear]: blueprint eq:lt:gradient-equation. *)
Lemma aer_test_coordinate_linear (i : I) : linear (aer_test_coordinate i).
Proof.
move=> c u v; apply: funext=> j.
change (aer_test_coordinate i (c *: u + v) j =
  c *: aer_test_coordinate i u j + aer_test_coordinate i v j).
by rewrite /aer_test_coordinate; case: ifP=> // _; rewrite scaler0 addr0.
Qed.

(** Source for [aer_test_coordinates_sum]: blueprint eq:lt:gradient-equation.
    Recover the full tuple by summing the separate coordinates. *)
Lemma aer_test_coordinates_sum (u : T) : \sum_i aer_test_coordinate i (u i) = u.
Proof.
apply: funext=> j.
have val_sum (F : I -> T) : (\sum_i F i) j = \sum_i F i j.
  by elim/big_ind2: _ => // f x g y <- <-.
rewrite val_sum (bigD1 j) //= /aer_test_coordinate eqxx.
rewrite big1 ?addr0 // => i ne.
by rewrite eq_sym (negPf ne).
Qed.

Variable N : W -> R.
Hypothesis hn : is_real_seminorm N.

(** Source for [aer_test_sum]: blueprint lt:scalar.
    Use the sum of the uniform norms so that inserting a
    single coordinate preserves its norm. *)
Definition aer_test_sum (u : T) := \sum_i N (u i).

(** Source for [aer_test_sum_one]: blueprint lt:scalar. *)
Lemma aer_test_sum_one i w : aer_test_sum (aer_test_coordinate i w) = N w.
Proof.
rewrite /aer_test_sum (bigD1 i) //= /aer_test_coordinate eqxx.
rewrite big1 ?addr0 // => j ne.
by rewrite (negPf ne) (real_seminorm_zero hn).
Qed.

(** Source for [aer_test_sum_bound]: blueprint lt:scalar. *)
Lemma aer_test_sum_bound (u : T) i : N (u i) <= aer_test_sum u.
Proof.
rewrite /aer_test_sum (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _; exact (real_seminorm_nonnegative hn _).
Qed.
End TestCoordinates.
