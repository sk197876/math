(** OpenAI (2026), Lemma 7.1. First order localisation of the Fourier tests *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitLaplacian FitLeibniz FitEvaluation FitMonomial FitAction FitDirectional FitIncrement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitWeightPlateau.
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
Local Notation Q := ((m+2)%:Z).
Local Notation modulate := (@aer_fit_modulate R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation dir := (@aer_fit_direction R m).
Local Notation phase k i := (ii*emb (nu k i)).
Variables (z u : coeff) (A B : R).
Hypotheses (zc : W 1 z A) (uc : W 1 u B) (plateau : mul u z = z).


(** Source for [aer_fit_plateau_zero]: blueprint eq:ce:moment.
    A nonzero value of the inner cutoff forces the value
    of the outer cutoff to be one. *)
Lemma aer_fit_plateau_zero x : V u x != 1 -> V z x = 0.
Proof.
move=> ne.
have pos : (0:int) <= 1 by [].
have same := aer_fit_value_multiply x pos uc zc.
rewrite plateau in same.
have live : V u x-1 != 0 by rewrite subr_eq0.
apply: (mulfI live).
by rewrite mulr0 mulrBl mul1r -same subrr.
Qed.

(** Source for [aer_fit_plateau_derivative]: blueprint eq:ce:moment.
    The product rule forces the same vanishing for the
    derivatives at every point outside this level set. *)
Theorem aer_fit_plateau_derivative x :
  V u x != 1 -> V z x = 0 /\ forall i, V (d i z) x = 0.
Proof.
move=> ne; have nil := aer_fit_plateau_zero ne.
split=> // i.
have low : (0:int) <= 1 by [].
have u0 := aer_fit_wiener_order low (le_refl _) uc.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have du := @aer_fit_differentiation_bound R m 0 i u B uc.
have dz := @aer_fit_differentiation_bound R m 0 i z A zc.
have high : W (`|0:int|+1) u B by rewrite normr0 add0r.
have left := aer_fit_multiply_bound (aer_fit_wiener_order
  (ltac:(by rewrite normr0) : `|0:int| <= 0) (le_refl _) du) z0.
have right := aer_fit_multiply_bound (aer_fit_wiener_order
  (ltac:(by rewrite normr0) : `|0:int| <= 0) (le_refl _) u0) dz.
have same := @aer_fit_multiply_leibniz R m 0 i u z B A high zc.
rewrite plateau in same.
have eqn := congr1 (fun a : coeff => V a x) same.
rewrite (aer_fit_value_add _ (le_refl _) left right)
  (aer_fit_value_multiply _ (le_refl _) du z0)
  (aer_fit_value_multiply _ (le_refl _) u0 dz) nil mulr0 add0r in eqn.
have live : V u x-1 != 0 by rewrite subr_eq0.
apply: (mulfI live).
by rewrite mulr0 mulrBl mul1r -eqn subrr.
Qed.
End FitWeightPlateau.
