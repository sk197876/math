(** OpenAI (2026), Lemma 7.1. Returning the corrected first moment to physical units *)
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
From Federer Require Import EuclideanInnerProduct.
From OpenAI2026aer Require Import FitTestCarrier FitRingCorrection FitCutoffs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMomentTests.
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
Hypotheses (hm : is_measure mu) (carried : mu (~` K) = 0%E).
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).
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

Variable ell : R.
Local Notation t := (D*ell).
Local Notation scale := ((t^+m)^-1).


(** Source for [aer_fit_moment_cost]: blueprint eq:ce:moment.
    The change of measure contributes the dimension of
    the base, and the change of height contributes one
    more factor. *)
Definition aer_fit_moment_cost := D^+m.+1*price.

Variables (n : nat) (cuts : nat -> {ffun 'I_m -> int} -> C)
  (b : {ffun 'I_m -> int} -> C) (B : R) (h : X -> E) (v : X -> R).
Local Notation z := (cuts 88%N).
Local Notation weight := (fun x => emb (scale*re (V z (h x))*(t^-1*v x))).
Local Notation rho := (D^-1).
Hypotheses (ep : 0 < ell) (large : 1 <= D)
  (room : 4*(128*rho) < pi) (family : @aer_fit_cutoffs R m n rho cuts b B)
  (inside : forall x, K x -> cube (h x)).

(** Source for [aer_fit_moment_tests]: blueprint eq:ce:moment.
    After cancelling the period scale, the test is
    evaluated at the base coordinate divided by the
    fitting radius. *)
Theorem aer_fit_moment_tests a A u :
  integrated h weight a -> W (-Q) a A -> test u ->
  exists I, integral (fun x => v x*u (D *: h x)) I /\
    `|I| <= (aer_fit_moment_cost*A)*ell*ell^+m.
Proof.
move=> data ac test0.
have dp := lt_le_trans ltr01 large.
have rp : 0 < rho by rewrite invr_gt0.
have tp := mulr_gt0 dp ep.
have margin := @aer_fit_ring_margin R rho rp room.
have agree x (kx : K x) (ne : u (D *: h x) != 0) : re (weight x) = scale*(t^-1*v x).
  by rewrite (@aer_fit_ring_test_value R m n rho rp cuts b B family
    D (h x) d.+1 u dp erefl test0 ne) (complex_re_one law) mulr1 re_embed.
have [I [iv bound]] := @aer_fit_test_carrier R X m mu K hm carried D h weight a A u
  (fun x => scale*(t^-1*v x)) large margin test0 data ac inside agree.
have scaled := @real_total_integral_scale R X mu hm _ _ (t*t^+m) iv.
have same : (fun x => t*t^+m*(scale*(t^-1*v x)*u (D *: h x))) =
    (fun x => v x*u (D *: h x)).
  apply: funext=> x.
  by rewrite !mulrA (mulfK (lt0r_neq0 (exprn_gt0 m tp))) (mulfV (lt0r_neq0 tp)) mul1r.
rewrite same in scaled.
exists (t*t^+m*I); split=> //.
have pos := ltW (mulr_gt0 tp (exprn_gt0 m tp)).
rewrite normrM (ger0_norm pos); apply: le_trans (ler_wpM2l pos bound) _.
have eqn : t*t^+m*(price*A) = (aer_fit_moment_cost*A)*ell*ell^+m.
  by rewrite /aer_fit_moment_cost (exprS D m) (exprMn m D); ring.
by rewrite eqn.
Qed.
End FitMomentTests.
