(** OpenAI (2026), Lemma 7.1. The measured first moment in physical coordinates *)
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
From OpenAI2026aer Require Import FitDyadicAction FitIntegratedArithmetic FitIntegratedMeasure FitIntegratedExtension FitMomentTransfer.
From Federer Require Import MeasureRestriction.
From OpenAI2026aer Require Import FitMomentPatch FitMomentComparison.
From OpenAI2026aer Require Import FitMomentPair.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPairPatch.
Variables (R : realType) (X : metricType R).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).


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

Variable l : nat.
Local Notation E := (R_n R m).
Local Notation Z := (R_n R l).
Local Notation norm := (inner_norm ip).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation patch := (@aer_fit_moment_patch R X m mu l).
Variables (base : X -> E) (vertical : X -> Z) (core : set X) (D : R)
  (c : Y -> R) (z : coeff).
Local Notation unit r := (D*r).
Local Notation scale r := (((unit r)^+m)^-1).
Local Notation h x r := (fun u : X => ((unit r)^-1 *: (base u-x) : Y)).
Local Notation v f r := (fun u : X => ((unit r)^-1 *: (vertical u-f (base u)) : Z)).
Local Notation piece x r := [set u : X | core u /\ norm (base u-x) <= 120*r].


(** Source for [aer_fit_pair_patch]: blueprint eq:ce:overlap.
    The vertical restriction of the cylinder is common to
    every radius. The horizontal restriction moves with
    the centre. Both the mass and the displacement are
    expressed in units of the period. *)
Definition aer_fit_pair_patch (A B H L M : R) (x : E) (r : R) (f : E -> Z) :=
  continuous (h x r) /\
  patch (h x r) (piece x r) (scale r) c z (v f r) A B H L M.
End FitPairPatch.
