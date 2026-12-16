(** OpenAI (2026), Lemma 7.1. Uniform constants for the localised moments *)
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
From OpenAI2026aer Require Import FitMomentPair FitPairPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMomentOrder.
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

Local Notation current := (@aer_fit_pair_patch R X m mu l base vertical core D c z).
Variables (A B H : R) (x : E) (r : R) (f : E -> Z).


(** Source for [aer_fit_moment_order]: blueprint eq:ce:overlap.
    The same measured data can be used after increasing
    either error bound. *)
Lemma aer_fit_moment_order L M L1 M1 :
  L <= L1 -> M <= M1 -> current A B H L M x r f -> current A B H L1 M1 x r f.
Proof.
move=> le1 le2 [ch [u [a [e [uc src ac ec [inv low test]]]]]].
split=> //; exists u,a,e; split=> //; split=> //.
- exact (aer_fit_wiener_order (le_refl _) le1 low).
move=> j g b rel cg.
have [w [int0 bound]] := test j g b rel cg.
exists w; split=> //; exact (aer_fit_wiener_order (le_refl _) le2 bound).
Qed.

(** Source for [aer_fit_moment_relative]: blueprint eq:ce:overlap.
    The old displacement is bounded by a fixed multiple
    of the relative height. Keeping this factor outside
    the two errors makes the constants independent of
    the fitting radius. *)
Theorem aer_fit_moment_relative beta u L M :
  0 <= u ->
  current A B H (L*(beta*u)) (2^+(m+2)*(M*(beta*u)^+2)) x r f ->
  current A B H (`|L*beta|*u) (`|2^+(m+2)*M*beta^+2|*u^+2) x r f.
Proof.
move=> up; apply: aer_fit_moment_order.
- rewrite mulrA; exact (ler_wpM2r up (ler_norm _)).
have same : 2^+(m+2)*(M*(beta*u)^+2) = 2^+(m+2)*M*beta^+2*u^+2
  by ring.
rewrite same.
exact (ler_wpM2r (sqr_ge0 u) (ler_norm _)).
Qed.
End FitMomentOrder.
