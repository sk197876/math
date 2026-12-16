(** OpenAI (2026), Lemma 7.1. Absolutely summable Fourier coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSumUP.
Variables (R : realType) (I : choiceType) (X : lmodType R).
Variable N : X -> R.


(** Source for [aer_fit_sum]: blueprint eq:ce:inverse.
    Take finite portions of the family in the inclusion order.
    The value of the series is independent of an enumeration. *)
Definition aer_fit_sum (f : I -> X) (x : X) :=
  forall e : R, 0 < e -> exists A : {fset I}, forall B : {fset I}, A `<=` B ->
    N ((\sum_(i <- B) f i)-x) < e.

(** Source for [aer_fit_absolute]: blueprint eq:ce:inverse.
    Bound all finite sums of norms by a common constant. *)
Definition aer_fit_absolute (f : I -> X) (C : R) :=
  forall A : {fset I}, (\sum_(i <- A) N (f i)) <= C.

(** Source for [aer_fit_sum_laws]: blueprint eq:ce:inverse.
    Prescribe the value of the summation operator whenever the
    family has a sum. *)
Definition aer_fit_sum_laws (S : (I -> X) -> X) :=
  forall f x, aer_fit_sum f x -> S f = x.

(** Source for [aer_fit_sum_partition]: blueprint eq:ce:inverse.
    Split a finite sum into its part on a given subset and
    the part on the complement. *)
Lemma aer_fit_sum_partition (Y : zmodType) (f : I -> Y) (A B : {fset I}) :
  A `<=` B ->
  (\sum_(i <- B) f i) = (\sum_(i <- A) f i)+(\sum_(i <- B `\` A) f i).
Proof.
move=> ab.
have left : [fset x in B | x \in A] = A.
  apply/fsetP=> i; rewrite !inE.
  case ai : (i \in A); last by rewrite andbF.
  by rewrite (fsubsetP ab i ai).
have right : [fset x in B | x \notin A] = B `\` A.
  by apply/fsetP=> i; rewrite !inE andbC.
by rewrite (big_fsetID _ (fun i => i \in A)) /= left right.
Qed.

Hypothesis gn : is_real_norm N.

(** Source for [aer_fit_norm_finite_sum]: blueprint eq:ce:inverse.
    Apply the triangle inequality to each finite sum. *)
Lemma aer_fit_norm_finite_sum (A : {fset I}) (f : I -> X) :
  N (\sum_(i <- A) f i) <= \sum_(i <- A) N (f i).
Proof.
elim/big_ind2: _=> [|a b c d ha hb|i _].
- by rewrite (real_seminorm_zero gn.1).
- exact (le_trans (real_seminorm_triangle gn.1 _ _) (lerD ha hb)).
exact: le_refl.
Qed.

(** Source for [aer_fit_sum_bound]: blueprint eq:ce:inverse.
    Every common bound on the norms of the finite sums also
    bounds the norm of their limit. *)
Lemma aer_fit_sum_bound (f : I -> X) (x : X) C :
  aer_fit_sum f x ->
  (forall A : {fset I}, N (\sum_(i <- A) f i) <= C) -> N x <= C.
Proof.
move=> sf bd; rewrite leNgt; apply/negP=> h.
have e : 0 < N x-C by rewrite subr_gt0.
have [A tail] := sf _ e.
pose y := \sum_(i <- A) f i.
have tri : N x <= N (y-x) + N y.
  rewrite (real_seminorm_subtract gn.1 y x).
  by have := real_seminorm_triangle gn.1 (x-y) y; rewrite subrK.
have small : N (y-x) < N x-C := tail A (fsubset_refl _).
have bound : N y <= C := bd A.
by lra.
Qed.

(** Source for [aer_fit_sum_unique]: blueprint eq:ce:inverse.
    Approximate both values by the sum over the union of the
    two finite sets chosen for a given accuracy. *)
Lemma aer_fit_sum_unique (f : I -> X) (x y : X) :
  aer_fit_sum f x -> aer_fit_sum f y -> x = y.
Proof.
move=> sx sy.
have zero : N (x-y) = 0.
  apply/eqP; rewrite eq_le (real_seminorm_nonnegative gn.1) andbT.
  rewrite leNgt; apply/negP=> pos.
  have e : 0 < N (x-y)/2 by lra.
  have [A ax] := sx _ e; have [B by'] := sy _ e.
  pose z := \sum_(i <- A `|` B) f i.
  have zx : N (z-x) < N (x-y)/2 := ax _ (fsubsetUl A B).
  have zy : N (z-y) < N (x-y)/2 := by' _ (fsubsetUr A B).
  have tri := real_seminorm_triangle gn.1 (x-z) (z-y).
  rewrite addrA subrK (real_seminorm_subtract gn.1 x z) in tri.
  by lra.
exact (subr0_eq (gn.2 _ zero)).
Qed.
End FitSumUP.
