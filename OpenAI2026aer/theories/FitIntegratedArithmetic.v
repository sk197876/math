(** OpenAI (2026), Lemma 7.1. Arithmetic of the projected distributions *)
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
From OpenAI2026aer Require Import FitPrincipal FitResolvent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIntegratedArithmetic.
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
Hypotheses (lin : aer_fit_linear_action A)
  (unique : forall f x y, A f x -> A f y -> x = y).
Local Notation integrated := (@aer_fit_integrated R m X A h).
Local Notation eqn := (@aer_fit_equal R m).
Local Notation t := (-Q-1).
Local Notation ord := [the finType of 'I_m].
Local Notation div u := (fun k => \sum_(i<m) d i (u i) k).


(** Source for [aer_fit_integrated_frequencies]: blueprint eq:ce:moment.
    A constant test recovers all coefficients of the measure. *)
Lemma aer_fit_integrated_frequencies q a :
  integrated q a -> freq q a.
Proof.
move=> [_ rule] k.
have integral := rule _ _ (@aer_fit_constant_bound R m 1 Q) k.
rewrite aer_fit_multiply_constant mul1r in integral.
move: integral; congr (A _ _).
by apply: funext=> x; rewrite aer_fit_value_constant mul1r.
Qed.

(** Source for [aer_fit_frequency_unique]: blueprint eq:ce:moment.
    Uniqueness is needed only for weighted integrals whose
    existence has been proved. *)
Lemma aer_fit_frequency_unique q a b :
  freq q a -> freq q b -> a = b.
Proof.
by move=> ua ub; apply: funext=> k; exact (@unique _ _ _ (ua k) (ub k)).
Qed.

(** Source for [aer_fit_frequency_subtract]: blueprint eq:ce:moment.
    Subtract the horizontal part of a vertical row. *)
Lemma aer_fit_frequency_subtract u v a b :
  freq u a -> freq v b -> freq (fun x => u x-v x) (fun k => a k-b k).
Proof.
move=> ua vb k.
have eq := aer_fit_action_subtract lin (ua k) (vb k).
move: eq; congr (A _ _); by apply: funext=> x; rewrite mulrBl.
Qed.

(** Source for [aer_fit_frequency_scale]: blueprint eq:ce:moment.
    The same normalising constant may be applied to all terms. *)
Lemma aer_fit_frequency_scale u a c :
  freq u a -> freq (fun x => c*u x) (fun k => c*a k).
Proof.
move=> ua k.
have [_ _ scale] := lin.
have eq := scale c _ _ (ua k).
move: eq; congr (A _ _); by apply: funext=> x; rewrite mulrA.
Qed.

(** Source for [aer_fit_frequency_sum]: blueprint eq:ce:moment.
    Sums over the ambient or base coordinates are finite. *)
Lemma aer_fit_frequency_sum (I : finType) (u : I -> X -> C) (a : I -> coeff) :
  (forall i, freq (u i) (a i)) ->
  freq (fun x => \sum_i u i x) (fun k => \sum_i a i k).
Proof.
move=> each k.
have eq := @aer_fit_action_sum R X A lin _ (index_enum I)
  (fun i x => u i x*P (-k) (h x)) (fun i => a i k) (fun i => each i k).
move: eq; congr (A _ _); by apply: funext=> x; rewrite mulr_suml.
Qed.

(** Source for [aer_fit_frequency_integrand]: blueprint eq:ce:moment.
    A smooth coefficient may be evaluated on the base before
    projecting or convolved afterwards. *)
Lemma aer_fit_frequency_integrand u a c :
  integrated u a -> aer_fit_admits Q c ->
  freq (fun x => V c (h x)*u x) (mul c a).
Proof.
move=> [_ rule] [B bc] k.
have eq := rule _ _ bc k.
move: eq; congr (A _ _); by apply: funext=> x; rewrite mulrA.
Qed.

(** Source for [aer_fit_frequency_row]: blueprint eq:ce:moment.
    Contract a row of smooth coefficients with a row of
    projected measures. *)
Theorem aer_fit_frequency_row (I : finType) (u : I -> X -> C)
    (a c : I -> coeff) :
  (forall i, integrated (u i) (a i)) -> (forall i, aer_fit_admits Q (c i)) ->
  freq (fun x => \sum_i V (c i) (h x)*u i x) (fun k => \sum_i mul (c i) (a i) k).
Proof.
move=> ua cc.
exact (@aer_fit_frequency_sum I _ _ (fun i => aer_fit_frequency_integrand (ua i) (cc i))).
Qed.
End FitIntegratedArithmetic.
