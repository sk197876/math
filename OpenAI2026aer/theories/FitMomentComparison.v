(** OpenAI (2026), Lemma 7.1. Subtraction of two localised first moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitPhase FitAction RealIntegrals FitCurve FitMeasure.
From Federer Require Import ComplexScalarCoordinateBounds MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws.
From Federer Require Import GrassmannAbbreviations RealMetricBackground CompactCarriedContinuousIntegral RadonMeasureUP.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm EuclideanCoordinateTopology
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness.
From OpenAI2026aer Require Import BundleCut FitContinuousAction FitIntegratedSeries FitSmooth
  FitEvaluation FitScalarMode.
From OpenAI2026aer Require Import FitDyadicAction FitIntegratedArithmetic FitMomentTransfer FitIntegratedDifference.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMomentComparison.
Variables (R : realType) (X : metricType R).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation c := (@aer_fit_complex R).

Local Notation line := (real_line_metric R).
Local Notation rc f := (continuous (f : X -> line)).
Variable m : nat.
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space ip).
Local Notation W := (@aer_fit_wiener R m).
Local Notation Q := ((m+2)%:Z).
Local Notation V := (@aer_fit_function R m).
Local Notation P := (@aer_fit_character R m).
Local Notation ct := (@aer_fit_complex_field R X).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation test := (@aer_fit_scalar_test R m).
Local Notation ii := (ComplexScalars.ii R).

Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation integrated := (@aer_fit_integrated R m X action).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation pair := (@aer_fit_pair_coordinates R m X).
Variables (h : X -> Y) (f g w : X -> C).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Variables (z d a b u : coeff) (B D A H lambda : R).
Hypotheses (lp : 0 <= lambda) (zc : W Q z B) (dc : W Q d D)
  (source : integrated h w u)
  (first : integrated h f a) (second : integrated h g b)
  (ac : W (-Q) a A) (bc : W (-Q) b H).


(** Source for [aer_fit_moment_comparison]: blueprint eq:ce:overlap.
    The two cells use different weight functions. Their
    localised first moments can be subtracted once the
    multipliers equal one in a common smaller ball. *)
Theorem aer_fit_moment_comparison :
  (forall x, V z (h x) != 0 -> V d (h x)*w x = emb lambda*f x-g x) ->
  W (-Q) (mul z (mul d u)) (B*(lambda*A+H)).
Proof.
move=> same.
have fs := aer_fit_integrated_scale hm (emb lambda) first.
have difference := aer_fit_integrated_subtract (aer_fit_measure_linear hm) fs second.
have left := aer_fit_integrated_convolution (aer_fit_integrated_convolution source dc) zc.
have right := aer_fit_integrated_convolution difference zc.
have eqn : (fun x => V z (h x)*(V d (h x)*w x)) =
    (fun x => V z (h x)*(emb lambda*f x-g x)).
  apply: funext=> x; case: (eqVneq (V z (h x)) 0)=> [nil|ne].
  - by rewrite nil !mul0r.
  by rewrite (same x ne).
rewrite eqn in left.
have lf := aer_fit_integrated_frequencies left.
have rf := aer_fit_integrated_frequencies right.
have unique : mul z (mul d u) = mul z (fun k => emb lambda*a k-b k).
  apply: funext=> k; exact (aer_fit_measure_unique (lf k) (rf k)).
have low : W `|-Q| z B by rewrite normrN ger0_norm.
have la := aer_fit_wiener_scale (emb lambda) ac.
rewrite complex_modulus_real (ger0_norm lp) in la.
rewrite unique; exact (aer_fit_multiply_bound low (aer_fit_wiener_subtract la bc)).
Qed.
End FitMomentComparison.
