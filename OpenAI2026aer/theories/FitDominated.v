(** OpenAI (2026), Lemma 7.1. Integral bounds on the restricted support *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDominated.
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


(** Source for [aer_fit_dominated]: blueprint eq:ce:moment.
    It is enough to exhibit an integrable majorant on a carrier
    of the restricted measure. *)
Definition aer_fit_dominated (f : X -> R) b :=
  exists g, int g b /\ forall x, U x -> f x <= g x.
Local Notation dom := aer_fit_dominated.
Hypothesis hm : is_measure mu.

(** Source for [aer_fit_dominated_order]: blueprint eq:ce:moment.
    Pointwise comparison uses only the carrier. *)
Lemma aer_fit_dominated_order f g b :
  dom g b -> (forall x, U x -> f x <= g x) -> dom f b.
Proof.
move=> [u [ui high]] low; exists u; split=> // x ux.
exact (le_trans (low x ux) (high x ux)).
Qed.

(** Source for [aer_fit_dominated_sum]: blueprint eq:ce:moment.
    Add the majorants before estimating the actual weights. *)
Lemma aer_fit_dominated_sum f g a b :
  dom f a -> dom g b -> dom (fun x => f x+g x) (a+b).
Proof.
move=> [u [ui hu]] [v [vi hv]]; exists (fun x => u x+v x); split.
- exact (real_total_integral_add hm ui vi).
by move=> x ux; exact (lerD (hu x ux) (hv x ux)).
Qed.

(** Source for [aer_fit_dominated_scale]: blueprint eq:ce:moment.
    Use the same normalisation in the estimate and the integral. *)
Lemma aer_fit_dominated_scale f a k :
  0 <= k -> dom f a -> dom (fun x => k*f x) (k*a).
Proof.
move=> kp [u [ui high]]; exists (fun x => k*u x); split.
- exact (real_total_integral_scale hm k ui).
by move=> x ux; exact (ler_wpM2l kp (high x ux)).
Qed.

(** Source for [aer_fit_dominated_control]: blueprint eq:ce:moment.
    Real and imaginary parts are controlled by the same
    majorant, which only needs to hold almost everywhere. *)
Lemma aer_fit_dominated_control (q : X -> C) M :
  measure_almost_everywhere mu U ->
  dom (fun x => N (q x)) M -> aer_fit_control action q (2*M).
Proof.
move=> full [u [ui high]] f y d [fr fi] dp bound.
have dom0 x (ux : U x) : N (f x) <= d*u x := le_trans (bound x) (ler_wpM2l dp (high x ux)).
have br : `|re y| <= d*M.
  apply: (aer_real_integral_bound_ae hm fr (real_total_integral_scale hm d ui)).
  apply: (measure_almost_everywhere_mono hm _ full)=> x ux.
  exact (le_trans (complex_modulus_real_part_bound _) (dom0 x ux)).
have bi : `|im y| <= d*M.
  apply: (aer_real_integral_bound_ae hm fi (real_total_integral_scale hm d ui)).
  apply: (measure_almost_everywhere_mono hm _ full)=> x ux.
  exact (le_trans (complex_modulus_imaginary_part_bound _) (dom0 x ux)).
have eqn : y = c (re y) (im y) := complex_decomposition law y.
rewrite [y in N y]eqn.
apply: le_trans (aer_fit_complex_bound _ _) _.
rewrite [d*(2*M)]mulrCA mulr_natl mulr2n.
exact (lerD br bi).
Qed.

Variable mass : R.
Hypothesis total : mu setT = mass%:E.

(** Source for [aer_fit_dominated_constant]: blueprint eq:ce:moment.
    A constant majorant uses the total mass in the cylinder. *)
Lemma aer_fit_dominated_constant a : dom (fun _ => a) (a*mass).
Proof.
have small : (mu setT < +oo)%E by rewrite total ltry.
have hi := @constant_integral R X mu hm small a.
rewrite total /= in hi.
by exists (fun _ => a); split.
Qed.

(** Source for [aer_fit_dominated_first]: blueprint eq:ce:moment.
    Reduce a linear error to a quadratic error at the same
    amplitude. This also handles a degenerate carrier. *)
Lemma aer_fit_dominated_first f a B :
  0 < a -> dom (fun x => f x^+2) (B*a^+2*mass) ->
  dom f ((B+1)*a*mass).
Proof.
move=> ap energy.
have sum := aer_fit_dominated_sum energy (aer_fit_dominated_constant (a^+2)).
have ip : 0 <= a^-1 by rewrite invr_ge0; exact: ltW.
have scaled := aer_fit_dominated_scale ip sum.
have eqn : a^-1*(B*a^+2*mass+a^+2*mass) = (B+1)*a*mass.
  by apply: (mulfI (lt0r_neq0 ap)); rewrite mulrA mulfV ?lt0r_neq0 // mul1r; ring.
rewrite eqn in scaled; apply: (aer_fit_dominated_order scaled)=> x _.
rewrite mulrC ler_pdivlMr //.
have sq := sqr_ge0 (f x-a).
have sum0 := addr_ge0 (sqr_ge0 (f x)) (sqr_ge0 a).
by lra.
Qed.
End FitDominated.
