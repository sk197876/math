(** OpenAI (2026), Lemma 7.1. Extension of the moment measures to the common bundle *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitPhase FitAction RealIntegrals FitCurve FitMeasure FitContinuousAction FitTestPhysical FitPatchData.
From Federer Require Import ComplexScalarCoordinateBounds MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP CircularTrigonometrySealed RealMetricBackground CompactCarriedContinuousIntegral RadonMeasureUP.
From Federer Require Import MeasureIntegralAlmostEquality MeasureAlmostBasic.
From OpenAI2026aer Require Import FitLaplacian FitIntegratedSeries.
From Federer Require Import MeasureRestriction MeasureSubsetIntegral RestrictedIntegralIdentity
  RealSubsetIntegralGraph.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitIntegratedExtension.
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

Variables (m : nat) (mu : set X -> \bar R) (K : set X).
Hypotheses (hm : is_measure mu) (mk : measure_measurable mu K).
Local Notation cut := (measure_restrict mu K).
Local Notation action := (@aer_fit_measure_action R X).
Local Notation int mu0 f a := (is_measure_integral mu0 (real_total_integrand f) a%:E).
Local Notation E := (R_n R m).
Local Notation V := (@aer_fit_function R m).
Variable h : X -> E.
Local Notation integrated mu0 := (@aer_fit_integrated R m X (action mu0) h).


(** Source for [aer_fit_restriction_transfer]: blueprint eq:ce:overlap.
    The integral over a measurable restriction equals the
    integral of any extension by zero. *)
Lemma aer_fit_restriction_transfer (f g : X -> R) v :
  int cut f v -> (forall x, K x -> g x = f x) -> (forall x, ~ K x -> g x = 0) ->
  int mu g v.
Proof.
move=> fi same off.
apply: (@real_subset_integral_total R X mu K f g v%:E same off).1.
exact ((@restricted_integral_zero_extension_iff R X mu hm K _ _ mk).1 fi).
Qed.

(** Source for [aer_fit_integrated_extension]: blueprint eq:ce:overlap.
    Extend the Fourier representation, including all
    periodic test multipliers, by zero outside the
    horizontal cell. The two fits can then be compared
    using a single measure. *)
Theorem aer_fit_integrated_extension (f g : X -> C) a :
  integrated cut f a ->
  (forall x, K x -> g x = f x) -> (forall x, ~ K x -> g x = 0) ->
  integrated mu g a.
Proof.
move=> [bounded test] same off; split=> // z B zc k.
have [fr fi] := test z B zc k.
split.
- apply: (aer_fit_restriction_transfer fr).
  + by move=> x hx; rewrite (same x hx).
  by move=> x nx; rewrite (off x nx) mul0r mulr0 re_zero.
apply: (aer_fit_restriction_transfer fi).
- by move=> x hx; rewrite (same x hx).
by move=> x nx; rewrite (off x nx) mul0r mulr0 im_zero.
Qed.
End FitIntegratedExtension.
