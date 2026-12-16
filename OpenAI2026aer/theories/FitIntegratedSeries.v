(** OpenAI (2026), Lemma 7.1. Fourier tests of a weighted projected measure *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitLaplacian FitLeibniz FitEvaluation FitMonomial FitAction FitDirectional FitIncrement.
From OpenAI2026aer Require Import FitModulationDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIntegratedSeries.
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
Variable X : Type.
Variable A : (X -> C) -> C -> Prop.
Variable h : X -> E.
Local Notation freq := (@aer_fit_frequencies R m X A h).


(** Source for [aer_fit_integrated]: blueprint eq:ce:moment.
    This predicate combines the negative norm bound with the
    formula identifying multiplication by a smooth cutoff. *)
Definition aer_fit_integrated (q : X -> C) (a : coeff) :=
  (exists M, W (-Q) a M) /\
  forall c B, W Q c B -> forall k,
    A (fun x => V c (h x)*(q x*P (-k) (h x))) (mul c a k).
Local Notation integrated := aer_fit_integrated.

Hypothesis linearA : aer_fit_linear_action A.

(** Source for [aer_fit_integrated_series]: blueprint eq:ce:moment.
    A priori existence of the integrals with continuous weights
    suffices. The series computes their values. *)
Lemma aer_fit_integrated_series q a M :
  0 <= M -> aer_fit_control A q M -> freq q a ->
  (forall c B, W Q c B -> forall k, exists y,
    A (fun x => V c (h x)*(q x*P (-k) (h x))) y) ->
  integrated q a.
Proof.
move=> mp bound qa existsI; split.
- exists ((2^+m*2)*M); exact (aer_fit_frequency_bound mp bound qa).
move=> c B bc k; have [y iy] := existsI c B bc k.
by rewrite (@aer_fit_action_multiply R m X A h linearA q a c M B k y mp bound qa bc iy).
Qed.

(** Source for [aer_fit_integrated_value]: blueprint eq:ce:moment.
    Integrate a single modulated test. *)
Lemma aer_fit_integrated_value q a z B k :
  integrated q a -> W (Q+1) z B ->
  A (fun x => q x*V (modulate (-k) z) (h x)) (mul z a k).
Proof.
move=> [_ rule] zc.
have pos : 0 <= Q+1 by apply: addr_ge0.
have low : Q <= Q+1 by rewrite lerDl ler01.
have same : (fun x => q x*V (modulate (-k) z) (h x)) =
    (fun x => V z (h x)*(q x*P (-k) (h x)))
  by apply: funext=> x; rewrite (aer_fit_modulate_value _ _ pos zc) mulrCA.
rewrite same; exact (rule _ _ (aer_fit_wiener_order low (le_refl _) zc) k).
Qed.

(** Source for [aer_fit_integrated_derivative]: blueprint eq:ce:moment.
    Integrating the differentiated cutoff gives the negative
    distributional derivative. No boundary term remains. *)
Theorem aer_fit_integrated_derivative q a z B i k :
  integrated q a -> W (Q+1+1) z B ->
  A (fun x => q x*V (d i (modulate (-k) z)) (h x)) (-mul z (d i a) k).
Proof.
move=> [[M ac] rule] high.
have less : Q+1 <= Q+1+1 by rewrite lerDl ler01.
have zc := aer_fit_wiener_order less (le_refl _) high.
have low : Q <= Q+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have dz := aer_fit_differentiation_bound i zc.
have [_ _ scale] := linearA.
have integral := aer_fit_action_subtract linearA (rule _ _ dz k)
  (scale (phase k i) _ _ (rule _ _ z0 k)).
have same : (fun x => q x*V (d i (modulate (-k) z)) (h x)) =
    (fun x => V (d i z) (h x)*(q x*P (-k) (h x)) -
      phase k i*(V z (h x)*(q x*P (-k) (h x)))).
  by apply: funext=> x; rewrite (aer_fit_mode_value _ _ _ zc); ring.
have aa : W (-Q-1+1) a M by rewrite subrK.
have zz : W (`|-Q-1|+1) z B.
  by rewrite -opprD normrN ger0_norm //; apply: addr_ge0.
have prod := congr1 (fun f : coeff => f k) (aer_fit_multiply_leibniz i zz aa).
change (phase k i*mul z a k = mul (d i z) a k+mul z (d i a) k) in prod.
rewrite prod opprD addrA subrr add0r in integral.
by rewrite same.
Qed.
End FitIntegratedSeries.
