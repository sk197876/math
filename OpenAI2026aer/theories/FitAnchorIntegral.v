(** OpenAI (2026), Lemma 7.1. A lower bound for the localised constant Fourier coefficient *)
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
From Federer Require Import MeasureAlmostUP.
From OpenAI2026aer Require Import FitTestCarrier IntegralCauchy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAnchorIntegral.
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
Hypotheses (hm : is_measure mu) (full : measure_almost_everywhere mu K).
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation E := (R_n R m).
Local Notation q := ((m+2)%N).
Local Notation Q := (q%:Z).
Local Notation d := ((q+q)%N).
Local Notation test := (@aer_fit_test R m d.+1).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation W := (@aer_fit_wiener R m).
Local Notation cube := (@aer_fit_cube R m).
Variable D : R.
Local Notation price := ((2^+m*2)*((m%:R+1)^+d*D^+d.+1)).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation integrated := (@aer_fit_integrated R m X action).

Variables (f : X -> R) (I0 : R).
Hypothesis val : int f I0.


(** Source for [aer_fit_anchor_point]: blueprint eq:ce:moment.
    A positive test integral supplies a point in the
    carrier at which the test does not vanish. *)
Lemma aer_fit_anchor_point :
  0 < I0 -> exists x, K x /\ f x != 0.
Proof.
move=> ip; apply: contrapT=> no.
have bound : I0 <= 0.
  apply: (aer_real_integral_le_ae hm val (real_total_zero_integral hm)).
  apply: (measure_almost_everywhere_mono hm _ full)=> x hx.
  change (f x <= 0).
  case: (eqVneq (f x) 0)=> [eqn|ne]; first by rewrite eqn.
  by case: no; exists x.
by rewrite ltNge bound in ip.
Qed.


Variables (h : X -> E) (w : X -> R) (a z : coeff) (B scale : R).
Hypotheses (cp : 0 <= scale)
  (mass : integrated h (fun x => emb (w x)) a)
  (zc : W Q z B)
  (pc : forall u, exists q, 0 <= q /\ V z u = emb q)
  (positive : forall x, K x -> 0 <= w x)
  (high : forall x, K x -> f x <= 1)
  (plateau : forall x, K x -> f x != 0 -> w x = scale /\ V z (h x) = 1).

(** Source for [aer_fit_anchor_integral]: blueprint eq:ce:moment.
    Both multipliers of the projected mass are equal to
    one on the support of the fixed test, apart from the
    prescribed normalising factor. *)
Theorem aer_fit_anchor_integral : scale*I0 <= N (mul z a 0).
Proof.
have raw := (@aer_fit_integrated_test R X m mu h _ a z B mass zc).1.
apply: le_trans _ (le_trans (ler_norm _) (complex_modulus_real_part_bound _)).
apply: (aer_real_integral_le_ae hm (real_total_integral_scale hm scale val) raw).
apply: (measure_almost_everywhere_mono hm _ full)=> x hx.
change (scale*f x <= re (V z (h x)*emb (w x))).
case: (eqVneq (f x) 0)=> [nil|ne].
- have [r [rp eqn]] := pc (h x).
  rewrite nil mulr0 eqn (complex_re_scale law) re_embed.
  exact (mulr_ge0 rp (@positive x hx)).
have [one eqn] := @plateau x hx ne.
rewrite one eqn mul1r re_embed.
by apply: le_trans (ler_wpM2l cp (@high x hx)) _; rewrite mulr1.
Qed.
End FitAnchorIntegral.
