(** OpenAI (2026), Lemma 7.1. The sum of a family of Fourier coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitSumUP FitSumExistence FitSumSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSum.
Variables (R : realType) (I : choiceType) (X : lmodType R).
Variable N : X -> R.
Hypothesis gn : is_real_norm N.


(** Source for [aer_fit_series]: blueprint eq:ce:inverse.
    Use the summation operator only on convergent families. *)
Definition aer_fit_series := @FitSeries.value R I X N gn.

(** Source for [aer_fit_series_specification]: blueprint eq:ce:inverse.
    Recover the prescribed sum. *)
Lemma aer_fit_series_specification :
  aer_fit_sum_laws N aer_fit_series.
Proof. exact (@FitSeries.laws R I X N gn). Qed.

(** Source for [aer_fit_series_finite]: blueprint eq:ce:inverse.
    An ordinary finite sum suffices for a trigonometric polynomial. *)
Lemma aer_fit_series_finite (f : I -> X) (A : {fset I}) :
  (forall i, i \notin A -> f i = 0) ->
  aer_fit_series f = \sum_(i <- A) f i.
Proof.
move=> off; apply: aer_fit_series_specification=> e ep.
exists A=> B ab.
have eqn : (\sum_(i <- B) f i) = \sum_(i <- A) f i.
  symmetry; apply: big_fset_incl ab _=> i _ hi; exact (off i hi).
by rewrite eqn subrr (real_seminorm_zero gn.1).
Qed.

(** Source for [aer_fit_series_converges]: blueprint eq:ce:inverse.
    Absolute summability implies convergence to the stated sum. *)
Theorem aer_fit_series_converges
    (complete : is_complete_metric_space (real_norm_metric_space gn))
    (f : I -> X) C :
  aer_fit_absolute N f C -> aer_fit_sum N f (aer_fit_series f).
Proof.
move=> bd.
have [x lim] := aer_fit_absolute_sum_exists complete bd.
by rewrite (@aer_fit_series_specification f x lim).
Qed.

(** Source for [aer_fit_series_bound]: blueprint eq:ce:inverse.
    The norm of the sum is at most any common bound on the
    finite sums of norms. *)
Theorem aer_fit_series_bound
    (complete : is_complete_metric_space (real_norm_metric_space gn))
    (f : I -> X) C :
  aer_fit_absolute N f C -> N (aer_fit_series f) <= C.
Proof.
move=> bd; apply: (aer_fit_sum_bound gn (aer_fit_series_converges complete bd))=> A.
exact (le_trans (aer_fit_norm_finite_sum gn A f) (bd A)).
Qed.
End FitSum.
