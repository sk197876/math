(** OpenAI (2026), Lemma 7.1. The integral error of the horizontal variation *)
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
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic StieltjesDistributionFunction.
From OpenAI2026aer Require Import WeightComparison.
From OpenAI2026aer Require Import FitDominated.
From Federer Require Import TensorUP Bilinear Hom FiniteCoordinates NormClassOneUP EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import FitMassCurve FitMassProfile FitMassTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMassComparison.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (U : set X).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (mass : R) (m : nat).
Hypotheses (hm : is_measure mu) (total : mu setT = mass%:E) (full : measure_almost_everywhere mu U).
Local Notation dom := (@aer_fit_dominated R X mu U).
Local Notation E := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation e := (@coordinate_basis R m).
Variables (f : E -> R) (L : E -> Hom E R^o).
Local Notation J := (@aer_fit_mass_test R m f L).
Local Notation g := (@aer_fit_dilation_divergence R m f L).
Hypothesis test : @aer_fit_mass_profile R m 74 f L.
Variables (h : X -> E) (w : X -> 'I_m -> E) (gap : X -> R) (theta C D : R).
Local Notation row x := (\sum_(i<m) J i (h x) (w x i)).
Local Notation error := (fun x => theta+(1+C)*gap x).
Local Notation price := (m%:R*(1+74)*(theta*mass+(1+C)*D)).
Hypotheses (tp : 0 <= theta) (cp : 0 <= C)
  (gp : forall x, U x -> 0 <= gap x) (gd : dom gap D)
  (bound : forall x, U x -> N (h x) <= 74 ->
    forall i, N (w x i-e i) <= error x).


(** Source for [aer_fit_mass_integrand]: blueprint ce:fit.
    Only the region of the base test needs a comparison
    between the columns of the two projections. *)
Lemma aer_fit_mass_integrand x :
  U x -> `|g (h x)-row x| <= m%:R*(1+74)*error x.
Proof.
move=> ux.
case: (leP (N (h x)) 74)=> [near|far].
- rewrite -[m%:R*_*_]mulrA.
  exact (@aer_fit_mass_trace_error R m f L 74 (h x) (ler0n R 74)
    (aer_fit_mass_size test _) (aer_fit_mass_gradient test _)
    (@aer_fit_mass_support R m 74 f L test _) (w x) _ (@bound x ux near)).
have [off zero] := @aer_fit_mass_support R m 74 f L test (h x) far.
have nil : row x = 0.
  apply: big1=> i _; by rewrite (@aer_fit_mass_test_off R m f L i _ off zero).2 (lin0 (hom_eval_linear _)).
rewrite nil /g off zero (lin0 (hom_eval_linear _)) mulr0 addr0 subr0 normr0.
exact (mulr_ge0 (mulr_ge0 (ler0n R _) (addr_ge0 ler01 (ler0n R _)))
  (addr_ge0 tp (mulr_ge0 (addr_ge0 ler01 cp) (@gp x ux)))).
Qed.

(** Source for [aer_fit_mass_comparison]: blueprint ce:fit.
    Subtract the stationary integral and use the integrated
    tilt bound for the remaining error. *)
Theorem aer_fit_mass_comparison y :
  int (fun x => row x) 0 -> int (fun x => g (h x)) y ->
  `|y| <= price.
Proof.
move=> stationary value.
have diff := real_total_integral_subtract hm value stationary.
rewrite subr0 in diff.
have upper := aer_fit_dominated_scale hm (addr_ge0 ler01 cp) gd.
have constant := @aer_fit_dominated_constant R X mu U hm mass total theta.
have both := aer_fit_dominated_sum hm constant upper.
have [r [ri le]] := aer_fit_dominated_scale hm
  (mulr_ge0 (ler0n R m) (addr_ge0 ler01 (ler0n R 74))) both.
apply: (aer_real_integral_bound_ae hm diff ri).
apply: (measure_almost_everywhere_mono hm _ full)=> x ux.
exact (le_trans (aer_fit_mass_integrand ux) (le x ux)).
Qed.
End FitMassComparison.
