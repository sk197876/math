(** OpenAI (2026), Lemma 7.1. Differentiating a local Fourier mode *)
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

Section FitModulationDerivative.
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


(** Source for [aer_fit_mode_derivative]: blueprint eq:ce:moment.
    A derivative on the test contributes the negative frequency.
    The second term differentiates the cutoff. *)
Lemma aer_fit_mode_derivative i k z :
  d i (modulate (-k) z) = modulate (-k)
    (fun j => d i z j-phase k i*z j).
Proof.
by apply: funext=> j; rewrite /d /modulate opprK ffunE intrD rmorphD; ring.
Qed.

(** Source for [aer_fit_mode_value]: blueprint eq:ce:moment.
    Evaluate the derivative before multiplication by the testing
    character. *)
Theorem aer_fit_mode_value i k z B x :
  W (Q+1) z B ->
  V (d i (modulate (-k) z)) x = (V (d i z) x-phase k i*V z x)*P (-k) x.
Proof.
move=> zc.
have pos : 0 <= Q by [].
have dz := aer_fit_differentiation_bound i zc.
have low : Q <= Q+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have sz := aer_fit_wiener_scale (phase k i) z0.
rewrite aer_fit_mode_derivative
  (aer_fit_modulate_value _ _ pos (aer_fit_wiener_subtract dz sz))
  (aer_fit_value_subtract _ pos dz sz) (aer_fit_value_scale _ _ pos z0).
done.
Qed.

(** Source for [aer_fit_mode_vanish]: blueprint eq:ce:moment.
    Where the cutoff and all its partial derivatives vanish,
    the modulated test vanishes to first order. *)
Lemma aer_fit_mode_vanish k z B x :
  W (Q+1) z B -> V z x = 0 -> (forall i, V (d i z) x = 0) ->
  V (modulate (-k) z) x = 0 /\ forall t, dir (modulate (-k) z) x t = 0.
Proof.
move=> zc nil off; split.
- have pos : 0 <= Q+1 by apply: addr_ge0.
  by rewrite (aer_fit_modulate_value _ _ pos zc) nil mul0r.
move=> t; rewrite /dir; apply: big1=> i _.
by rewrite (aer_fit_mode_value _ _ _ zc) off nil mulr0 subr0 mul0r mulr0.
Qed.
End FitModulationDerivative.
