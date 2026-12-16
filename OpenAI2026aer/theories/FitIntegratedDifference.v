(** OpenAI (2026), Lemma 7.1. Updating the weight in the integral representation *)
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
From OpenAI2026aer Require Import FitIntegratedSeries FitAlgebraLaws FitCommuting FitEqual.
From OpenAI2026aer Require Import FitPrincipal FitResolvent FitAssociative FitIntegratedArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIntegratedDifference.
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

Local Notation integrated := (@aer_fit_integrated R m X A h).
Local Notation sub a b := (fun k => a k-b k).


(** Source for [aer_fit_integrated_convolution]: blueprint eq:ce:moment.
    A smooth multiplier preserves the representation at
    every frequency, including after any further smooth
    localisation. *)
Lemma aer_fit_integrated_convolution f a b B :
  integrated f a -> W Q b B ->
  integrated (fun x => V b (h x)*f x) (mul b a).
Proof.
move=> [[M ac] rule] bc.
have pos : (0:int) <= Q by [].
have low : W `|-Q| b B by rewrite normrN (ger0_norm pos).
split; first by exists (B*M); exact (aer_fit_multiply_bound low ac).
move=> z Z zc k.
have high : W `|-Q| z Z by rewrite normrN (ger0_norm pos).
rewrite (aer_fit_multiply_associative high low ac).
have eqn := rule _ _ (aer_fit_multiply_smooth pos zc bc) k.
move: eqn; congr (A _ _); apply: funext=> x.
by rewrite (aer_fit_value_multiply _ pos zc bc) !mulrA.
Qed.

Hypothesis lin : aer_fit_linear_action A.

(** Source for [aer_fit_integrated_subtract]: blueprint eq:ce:moment.
    The two terms use the same test and measure. *)
Lemma aer_fit_integrated_subtract g f a b :
  integrated g a -> integrated f b ->
  integrated (fun x => g x-f x) (sub a b).
Proof.
move=> [[M ac] ha] [[N0 bc] hb].
split; first by exists (M+N0); exact (aer_fit_wiener_subtract ac bc).
move=> z Z zc k.
have high : W `|-Q| z Z by rewrite normrN ger0_norm.
rewrite (aer_fit_multiply_subtract high ac bc).
have eqn := aer_fit_action_subtract lin (ha z Z zc k) (hb z Z zc k).
move: eqn; congr (A _ _); apply: funext=> x.
by rewrite mulrBl mulrBr.
Qed.

(** Source for [aer_fit_integrated_difference]: blueprint eq:ce:moment.
    Subtracting a component of the graph correction from
    the height is convolution against the projected mass
    in the frequency representation. *)
Theorem aer_fit_integrated_difference q v u a c z B D :
  integrated q u -> integrated (fun x => q x*v x) a ->
  W Q c B -> W Q z D ->
  integrated (fun x => V z (h x)*(q x*(v x-V c (h x)))) (mul z (sub a (mul c u))).
Proof.
move=> mass height cc zc.
have eqn := aer_fit_integrated_subtract height (aer_fit_integrated_convolution mass cc).
have same : (fun x => q x*v x-V c (h x)*q x) = (fun x => q x*(v x-V c (h x)))
  by apply: funext=> x; rewrite mulrBr [V c _*_]mulrC.
rewrite same in eqn.
exact (aer_fit_integrated_convolution eqn zc).
Qed.
End FitIntegratedDifference.
