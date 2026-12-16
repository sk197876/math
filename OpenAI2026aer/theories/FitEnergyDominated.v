(** OpenAI (2026), Lemma 7.1. Bounds obtained by summing the normal variations *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitEnergyDominated.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (U : set X).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation C := (ComplexScalars.C R).
Local Notation N := (@complex_modulus R).
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation freq := (@aer_fit_frequencies R _ X action).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation c := (@aer_fit_complex R).
Hypothesis hm : is_measure mu.
Variable mass : R.
Hypothesis total : mu setT = mass%:E.
Local Notation dom := (@aer_fit_dominated R X mu U).


(** Source for [aer_fit_energy_dominated]: blueprint eq:ce:moment.
    Add the stationarity integrand to a constant. This gives
    an integrable majorant for the squared gap on the patch. *)
Lemma aer_fit_energy_dominated (f h : X -> R) b :
  int h 0 -> (forall x, U x -> f x <= 8*h x+b) ->
  dom f (b*mass).
Proof.
move=> zero high.
have hi := real_total_integral_scale hm 8 zero.
rewrite mulr0 in hi.
have [g [gi bound]] := @aer_fit_dominated_constant R X mu U hm mass total b.
have all := real_total_integral_add hm hi gi.
rewrite add0r in all.
exists (fun x => 8*h x+g x); split=> // x ux.
exact (le_trans (high x ux) (lerD (le_refl _) (bound x ux))).
Qed.

(** Source for [aer_fit_energy_control]: blueprint eq:ce:moment.
    The same estimate controls the gap and its square,
    at first and second order in the amplitude. *)
Theorem aer_fit_energy_control (f h : X -> R) B a :
  0 < a -> int h 0 -> (forall x, U x -> (f x)^+2 <= 8*h x+B*a^+2) ->
  dom f ((B+1)*a*mass) /\ dom (fun x => (f x)^+2) (B*a^+2*mass).
Proof.
move=> ap zero high.
have energy := @aer_fit_energy_dominated (fun x => (f x)^+2) h (B*a^+2) zero high.
split=> //; exact (@aer_fit_dominated_first R X mu U hm mass total f a B ap energy).
Qed.

Variable m : nat.
Local Notation Y := (R_n R m).
Local Notation Q := ((m+2)%:Z).
Local Notation W := (@aer_fit_wiener R m).
Variable h : X -> Y.
Local Notation modes := (@aer_fit_frequencies R m X action h).
Hypothesis full : measure_almost_everywhere mu U.

(** Source for [aer_fit_dominated_modes]: blueprint eq:ce:moment.
    A majorant gives a quantitative bound for the weighted
    coefficients whether or not its own frequencies are used. *)
Theorem aer_fit_dominated_modes q a M :
  modes q a -> dom (fun x => N (q x)) M ->
  W (-Q) a ((2^+m*2)*(2*M)).
Proof.
move=> qa [g [gi bound]].
have mp : 0 <= M.
  have hi := @aer_real_integral_bound_ae R X mu hm (fun _ => 0) g 0 M
    (real_total_zero_integral hm) gi.
  rewrite normr0 in hi; apply: hi.
  apply: (measure_almost_everywhere_mono hm _ full)=> x ux.
  exact (le_trans (complex_modulus_ge0 _) (bound x ux)).
have dom0 : dom (fun x => N (q x)) M by exists g.
exact (aer_fit_frequency_bound (mulr_ge0 (ler0n R 2) mp)
  (aer_fit_dominated_control hm full dom0) qa).
Qed.

(** Source for [aer_fit_dominated_product]: blueprint eq:ce:moment.
    A bounded smooth coefficient may be inserted into a
    weighted integral without enlarging the carrier. *)
Lemma aer_fit_dominated_product (q : X -> C) f a M :
  0 <= a -> dom f M -> (forall x, U x -> N (q x) <= a*f x) ->
  dom (fun x => N (q x)) (a*M).
Proof.
move=> ap high bd; exact (aer_fit_dominated_order (aer_fit_dominated_scale hm ap high) bd).
Qed.
End FitEnergyDominated.
