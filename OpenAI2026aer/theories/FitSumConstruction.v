(** OpenAI (2026), Lemma 7.1. Existence of the sum of an absolutely summable family *)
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

Section FitSumConstruction.
Variables (R : realType) (I : choiceType) (X : lmodType R).
Variable N : X -> R.
Hypothesis gn : is_real_norm N.


(** Source for [aer_fit_sum_operator_exists]: blueprint eq:ce:inverse.
    The limit is unique. Extend the summation operator by zero
    on families having no limit. *)
Theorem aer_fit_sum_operator_exists :
  exists S : (I -> X) -> X, aer_fit_sum_laws N S.
Proof.
have each (f : I -> X) : exists y, forall x, aer_fit_sum N f x -> y = x.
  case: (pselect (exists t, aer_fit_sum N f t))=> [[t ht]|none].
  - exists t=> x hx; exact (aer_fit_sum_unique gn ht hx).
  exists 0=> x hx; exfalso; apply: none; by exists x.
by have [S spec] := choice each; exists S.
Qed.

End FitSumConstruction.
