(** OpenAI (2026), Lemma 7.1. Multiplication by a weight constant on the test support *)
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
From OpenAI2026aer Require Import FitWeakDivergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitWeightLocal.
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
Variables (z : coeff) (B : R) (u : X -> C) (c : C).
Hypotheses (zc : W (Q+1+1) z B)
  (off : forall x, u x != c ->
    V z (h x) = 0 /\ forall i, V (d i z) (h x) = 0).


(** Source for [aer_fit_weighted_test]: blueprint eq:ce:moment.
    An outer weight restricts the projected measures. The
    inner variation and its derivative see a constant value. *)
Lemma aer_fit_weighted_test k (q : 'I_m -> X -> C) (f : X -> C) x :
  (\sum_(i<m) (u x*q i x)*V (d i (modulate (-k) z)) (h x)) +
    (u x*f x)*V (modulate (-k) z) (h x) =
  c*((\sum_(i<m) q i x*V (d i (modulate (-k) z)) (h x)) +
    f x*V (modulate (-k) z) (h x)).
Proof.
have same a : (\sum_(i<m) (a*q i x)*V (d i (modulate (-k) z)) (h x)) +
    (a*f x)*V (modulate (-k) z) (h x) =
  a*((\sum_(i<m) q i x*V (d i (modulate (-k) z)) (h x)) +
    f x*V (modulate (-k) z) (h x)).
  rewrite mulrDr mulr_sumr [a*(f x*_)]mulrA; congr (_+_).
  by apply: eq_bigr=> i _; rewrite mulrA.
rewrite (same (u x)).
case: (eqVneq (u x) c)=> [->//|ne].
have [val der] := @off x ne.
have low : Q+1 <= Q+1+1 by rewrite lerDl ler01.
have bound := aer_fit_wiener_order low (le_refl _) zc.
have pos : 0 <= Q+1 by apply: addr_ge0.
have nil : (\sum_(i<m) q i x*V (d i (modulate (-k) z)) (h x)) = 0.
  apply: big1=> i _.
  by rewrite (aer_fit_mode_value _ _ _ bound) der val mulr0 subr0 mul0r mulr0.
by rewrite nil (aer_fit_modulate_value _ _ pos bound) val mul0r !mulr0 add0r !mulr0.
Qed.

(** Source for [aer_fit_weighted_divergence]: blueprint eq:ce:moment.
    The local divergence is unchanged when the measure is
    multiplied by the outer weight. *)
Theorem aer_fit_weighted_divergence (q : 'I_m -> X -> C) (a : 'I_m -> coeff)
    (f : X -> C) b :
  (forall i, integrated (fun x => u x*q i x) (a i)) ->
  integrated (fun x => u x*f x) b ->
  (forall k, A (fun x =>
    (\sum_(i<m) q i x*V (d i (modulate (-k) z)) (h x)) +
    f x*V (modulate (-k) z) (h x)) 0) ->
  eqn t z (div a) b.
Proof.
move=> qa fb test.
apply: (@aer_fit_weak_divergence R m X A h lin unique
  _ _ _ _ _ _ zc qa fb)=> k.
have [_ _ scale] := lin.
have main := scale c _ _ (test k); rewrite mulr0 in main.
move: main; congr (A _ _); apply: funext=> x.
exact (esym (aer_fit_weighted_test k q f x)).
Qed.
End FitWeightLocal.
