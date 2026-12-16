(** OpenAI (2026), Lemma 7.1. The summation operator *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals.
From Federer Require Import RealNormUP.
From OpenAI2026aer Require Import FitSumUP FitSumConstruction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type FitSeriesSignature.
(** Source for [value]: blueprint eq:ce:inverse.
    Sum the family of Fourier coefficients. *)
Parameter value : forall (R : realType) (I : choiceType) (X : lmodType R)
  (N : X -> R), is_real_norm N -> (I -> X) -> X.
(** Source for [laws]: blueprint eq:ce:inverse.
    Every convergent family has the prescribed value. *)
Parameter laws : forall (R : realType) (I : choiceType) (X : lmodType R)
  (N : X -> R) (gn : is_real_norm N), aer_fit_sum_laws N (@value R I X N gn).
End FitSeriesSignature.

Module FitSeries : FitSeriesSignature.
(** Source for [value]: blueprint eq:ce:inverse.
    Select a summation operator satisfying the convergence law. *)
Definition value (R : realType) (I : choiceType) (X : lmodType R)
    (N : X -> R) (gn : is_real_norm N) :=
  sval (constructive_indefinite_description
    (@aer_fit_sum_operator_exists R I X N gn)).
(** Source for [laws]: blueprint eq:ce:inverse.
    The chosen operator satisfies the convergence law. *)
Lemma laws (R : realType) (I : choiceType) (X : lmodType R)
    (N : X -> R) (gn : is_real_norm N) :
  aer_fit_sum_laws N (@value R I X N gn).
Proof.
exact (svalP (constructive_indefinite_description
  (@aer_fit_sum_operator_exists R I X N gn))).
Qed.
End FitSeries.
