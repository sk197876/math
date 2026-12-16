(** OpenAI (2026), Lemma 7.1. Changing the horizontal coordinates in a moment integral *)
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
From OpenAI2026aer Require Import FitDyadicAction FitIntegratedArithmetic FitIntegratedMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMomentTransfer.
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


(** Source for [aer_fit_integrated_scale]: blueprint eq:ce:overlap.
    Use the same change of normalisation on all the
    coefficients and the corresponding integral. *)
Lemma aer_fit_integrated_scale h f a (d : C) :
  integrated h f a -> integrated h (fun x => d*f x) (fun k => d*a k).
Proof.
move=> [[A ac] test]; split.
- exists (N d*A); exact (aer_fit_wiener_scale d ac).
move=> z B zc k.
have bc : W `|-Q| z B by rewrite normrN ger0_norm.
rewrite (aer_fit_multiply_scale d bc ac).
have [_ _ scale0] := aer_fit_measure_linear hm.
have eqn : (fun x => V z (h x)*(d*f x*P (-k) (h x))) =
    (fun x => d*(V z (h x)*(f x*P (-k) (h x))))
  by apply: funext=> x; rewrite -mulrA mulrCA.
rewrite eqn; exact (scale0 d _ _ (test z B zc k)).
Qed.

Variables (mass : R) (K : set X).
Hypotheses (hr : is_radon_measure mu) (total : mu setT = mass%:E)
  (compactK : compact K) (carried : mu (~` K) = 0%E).

(** Source for [aer_fit_moment_transfer]: blueprint eq:ce:overlap.
    Test the earlier moment in the coordinates of the
    second cell. Translation changes only the phases.
    Halving the radius selects the even frequencies. *)
Theorem aer_fit_moment_transfer h (g : X -> Y) z f a B :
  pair h g z -> continuous g -> ct f ->
  integrated h f a -> W (-Q) a B ->
  exists b, integrated g f b /\ W (-Q) b (2^+(m+2)*B).
Proof.
move=> rel cg cf src cap.
have [b [bf bc]] := @aer_fit_pair_action R m X action h (aer_fit_measure_linear hm)
  (m+2)%N g z f a B rel (aer_fit_integrated_frequencies src) cap.
have [b0 [freq val]] := @aer_fit_integrated_measure R X m g cg mu mass K hm hr total
  compactK carried f cf.
have eqn : b = b0.
  apply: funext=> k; exact (aer_fit_measure_unique (bf k) (freq k)).
exists b; split=> //; by rewrite eqn.
Qed.
End FitMomentTransfer.
