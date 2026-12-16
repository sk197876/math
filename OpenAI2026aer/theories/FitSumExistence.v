(** OpenAI (2026), Lemma 7.1. Completeness and absolute convergence *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitSumUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSumExistence.
Variables (R : realType) (I : choiceType) (X : lmodType R).
Variable N : X -> R.
Hypothesis gn : is_real_norm N.


(** Source for [aer_fit_absolute_core]: blueprint eq:ce:inverse.
    Choose a finite sum of norms within the prescribed error of
    the least upper bound of all such sums. *)
Lemma aer_fit_absolute_core (f : I -> X) C e :
  aer_fit_absolute N f C -> 0 < e ->
  exists A : {fset I}, forall B : {fset I}, A `<=` B ->
    (\sum_(i <- B `\` A) N (f i)) < e.
Proof.
move=> bd ep.
pose s := fun A : {fset I} => \sum_(i <- A) N (f i).
have hs : has_sup (range s).
  split.
  - exists (s fset0); by exists fset0.
  exists C=> _ [A _ <-]; exact (bd A).
have [_ [A _ <-] near] := sup_adherent ep hs.
exists A=> B ab.
have up : s B <= sup (range s) by apply: (sup_upper_bound hs); exists B.
rewrite /s (aer_fit_sum_partition _ ab) in up.
rewrite /s in near.
by lra.
Qed.

(** Source for [aer_fit_absolute_sum_exists]: blueprint eq:ce:inverse.
    Direct the finite subsets by inclusion. Absolute summability
    makes the partial sums Cauchy in the given complete space. *)
Theorem aer_fit_absolute_sum_exists
    (complete : is_complete_metric_space (real_norm_metric_space gn))
    (f : I -> X) C :
  aer_fit_absolute N f C -> exists x, aer_fit_sum N f x.
Proof.
move=> bd.
pose tail := fun A : {fset I} => [set B : {fset I} | A `<=` B].
pose F := filter_from setT tail.
have FF : Filter F.
  apply: filter_from_filter; first by exists fset0.
  move=> A B _ _; exists (A `|` B)=> // D d; split.
  - exact (fsubset_trans (fsubsetUl A B) d).
  exact (fsubset_trans (fsubsetUr A B) d).
have PF : ProperFilter F.
  apply: filter_from_proper FF _=> A _; exists A; exact: fsubset_refl.
pose s : {fset I} -> real_norm_metric_space gn :=
  fun A => \sum_(i <- A) f i.
have PS : ProperFilter (s @ F) := @fmap_proper_filter _ _ s F PF.
have CS : cauchy (s @ F).
  apply: cauchy_exP=> e ep.
  have [A core] := aer_fit_absolute_core bd ep.
  exists (s A); exists A=> // B ab.
  rewrite ballEmdist /=.
  change (N (s A-s B) < e).
  rewrite (real_seminorm_subtract gn.1) /s (aer_fit_sum_partition f ab)
    [X in X-_]addrC addrK.
  exact (le_lt_trans (aer_fit_norm_finite_sum gn _ f) (core B ab)).
have [x lim] := complete _ PS CS.
exists x=> e ep.
have [A _ last] := (cvg_ballP _ _).1 lim e ep.
exists A=> B ab.
have close := last B ab.
rewrite ballEmdist /= in close.
rewrite (real_seminorm_subtract gn.1).
exact close.
Qed.
End FitSumExistence.
