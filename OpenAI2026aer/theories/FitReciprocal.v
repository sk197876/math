(** OpenAI (2026), Lemma 7.1. The reciprocal square majorant *)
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

Section FitReciprocal.
Variable R : realType.
Local Notation v n := (1+n%:R:R).
Local Notation p n := (1/(v n)^+2).
Local Notation u n := (2/(v n)).


(** Source for [aer_fit_reciprocal_step]: blueprint eq:ce:inverse.
    Bound one term by a difference of reciprocals. *)
Lemma aer_fit_reciprocal_step n :
  p n <= u n-u n.+1.
Proof.
pose x := v n.
have low : 1 <= x by rewrite /x lerDl ler0n.
have pos : 0 < x by lra.
have next : 0 < x+1 by lra.
have both := mulr_gt0 pos next.
have eqn : 2/x-2/(x+1) = 2/(x*(x+1)).
  apply: (mulIf (lt0r_neq0 both)).
  rewrite mulrBl (divfK (lt0r_neq0 both)) !mulrA
    (divfK (lt0r_neq0 pos)) [2/(x+1)*x*_]mulrAC (divfK (lt0r_neq0 next)).
  by ring.
have succ : v n.+1 = x+1 by rewrite -addn1 natrD addrA.
rewrite succ eqn ler_pdivrMr ?exprn_gt0 // mulrAC ler_pdivlMr // mul1r.
change (is_true (x*(x+1) <= 2*x^+2)).
by nra.
Qed.

(** Source for [aer_fit_reciprocal_finite]: blueprint
    eq:ce:inverse. Inserting a missing nonnegative term can
    only increase the finite sum. *)
Lemma aer_fit_reciprocal_finite n (A : {fset nat}) :
  (forall i, i \in A -> (i < n)%N) ->
  (\sum_(i <- A) p i) <= 2-u n.
Proof.
elim: n A=> [|n ih] A low.
- have same : A = fset0.
    by apply/fsetP=> i; rewrite inE; case ai : (i \in A)=> //; have := low _ ai.
  by rewrite same big_seq_fset0 addr0 divr1 subrr.
have step := aer_fit_reciprocal_step n.
have pos : 0 <= p n by rewrite divr_ge0 ?ler01 ?sqr_ge0.
case: (boolP (n \in A))=> hit.
- have sub i (ai : i \in A `\ n) : (i < n)%N.
    move/fsetD1P: ai=> [ne a0].
    by rewrite ltn_neqAle ne; exact (low i a0).
  have le := ih _ sub.
  rewrite (big_fsetD1 _ hit) /=.
  by lra.
have sub i (ai : i \in A) : (i < n)%N.
  have ne : i != n by apply/eqP=> eqn; move: hit; rewrite -eqn ai.
  by rewrite ltn_neqAle ne; exact (low i ai).
have le := ih _ sub.
by lra.
Qed.

(** Source for [aer_fit_reciprocal]: blueprint eq:ce:inverse.
    Every finite set of nonnegative degrees has a common
    reciprocal-square bound. *)
Theorem aer_fit_reciprocal (A : {fset nat}) :
  (\sum_(i <- A) p i) <= 2.
Proof.
have [n bound] : exists n, forall i, i \in A -> (i < n)%N.
  elim/fset1U_rect: A=> [|x A _ [n low]].
  - by exists 0%N=> i; rewrite inE.
  exists (maxn x.+1 n)=> i /fset1UP[->|ai].
  - exact: leq_maxl.
  exact (leq_trans (low i ai) (leq_maxr _ _)).
have ap : 0 <= u n by rewrite divr_ge0 ?ler0n ?addr_ge0 ?ler01.
have le := aer_fit_reciprocal_finite bound.
by lra.
Qed.
End FitReciprocal.
