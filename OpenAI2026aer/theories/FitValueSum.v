(** OpenAI (2026), Lemma 7.1. Evaluating finite families of Fourier series *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitValueSum.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation cst := (@aer_fit_constant R m).
Local Notation zero := (fun _ : L => (0:C)).
Variable t : int.
Hypothesis tp : 0 <= t.


(** Source for [aer_fit_value_zero]: blueprint eq:ce:inverse.
    The zero sequence represents the zero function. *)
Lemma aer_fit_value_zero x : V zero x = 0.
Proof.
have pos : (0:int) <= 0 := le_refl _.
have bd := aer_fit_function_bound x pos (@aer_fit_wiener_zero R m 0).
by apply/eqP; rewrite -complex_modulus_eq0 eq_le bd complex_modulus_ge0.
Qed.

(** Source for [aer_fit_value_sequence]: blueprint eq:ce:inverse.
    An ordered sum represents the sum of the values.
    Keep the common coefficient estimate during induction. *)
Lemma aer_fit_value_sequence (I : Type) (s : seq I) (a : I -> coeff)
    (A : I -> R) x :
  (forall i, W t (a i) (A i)) ->
  W t (fun k => \sum_(i <- s) a i k) (\sum_(i <- s) A i) /\
  V (fun k => \sum_(i <- s) a i k) x = \sum_(i <- s) V (a i) x.
Proof.
move=> ac.
elim: s=> [|i s [bd eqn]].
- have null : (fun k => \sum_(i <- [::]) a i k) = zero
    by apply: funext=> k; rewrite big_nil.
  rewrite null !big_nil aer_fit_value_zero; split=> //.
  exact (@aer_fit_wiener_zero R m t).
have head : (fun k => \sum_(j <- i::s) a j k) =
    (fun k => a i k+\sum_(j <- s) a j k)
  by apply: funext=> k; rewrite big_cons.
rewrite head !big_cons; split; first exact (aer_fit_wiener_add (ac i) bd).
by rewrite (aer_fit_value_add x tp (ac i) bd) eqn.
Qed.

(** Source for [aer_fit_value_sum]: blueprint eq:ce:inverse.
    Evaluation commutes with a sum over a finite type. *)
Theorem aer_fit_value_sum (I : finType) (a : I -> coeff)
    (A : I -> R) x :
  (forall i, W t (a i) (A i)) ->
  V (fun k => \sum_i a i k) x = \sum_i V (a i) x.
Proof.
by move=> ac; exact (@aer_fit_value_sequence I (index_enum I) a A x ac).2.
Qed.
End FitValueSum.
