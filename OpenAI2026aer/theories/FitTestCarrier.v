(** OpenAI (2026), Lemma 7.1. Testing the first moment on the restricted bundle *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitTestCarrier.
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


(** Source for [aer_fit_integral_carrier]: blueprint eq:ce:moment.
    Equality on the carrier suffices for replacing a
    scalar integrand. *)
Lemma aer_fit_integral_carrier (f g : X -> R) I :
  int f I -> (forall x, K x -> f x = g x) -> int g I.
Proof.
move=> fi same; apply: (measure_integral_almost_equal hm fi).
apply: (measure_null_subset hm _ carried)=> x bad kx.
apply: bad; exists (f x)%:E; split; first exact/real_total_integrand_graph.
by rewrite real_total_integrand_graph (same x kx).
Qed.

(** Source for [aer_fit_integrated_test]: blueprint eq:ce:moment.
    The integral against a smooth periodic multiplier is
    the constant coefficient of the convolution. *)
Lemma aer_fit_integrated_test (h : X -> E) f a b B :
  integrated h f a -> W Q b B ->
  action (fun x => V b (h x)*f x) (mul b a 0).
Proof.
move=> [_ integ] bc.
have eqn := integ b B bc 0.
have same : (fun x => V b (h x)*(f x*P (-0) (h x))) =
    (fun x => V b (h x)*f x).
  apply: funext=> x; rewrite oppr0 /P big1 ?aer_fit_phase_zero ?mulr1 //.
  by move=> i _; rewrite ffunE mul0r.
by rewrite same in eqn.
Qed.

(** Source for [aer_fit_test_carrier]: blueprint eq:ce:moment.
    Only the carrier has to map into the period cube.
    The periodic continuation of the test elsewhere
    leaves the moment unchanged. *)
Theorem aer_fit_test_carrier (h : X -> E) f a B u (w : X -> R) :
  1 <= D -> 74/D < pi/2 -> test u ->
  integrated h f a -> W (-Q) a B ->
  (forall z, K z -> cube (h z)) ->
  (forall z, K z -> u (D *: h z) != 0 -> re (f z) = w z) ->
  exists I, int (fun z => w z*u (D *: h z)) I /\ `|I| <= price*B.
Proof.
move=> large room uc integ ac inside agree.
have [b [bc val]] := @aer_fit_physical_test R m D u large room uc.
have hi : W `|-Q| b price by rewrite normrN ger0_norm.
have le := aer_fit_wiener_coefficient 0 (aer_fit_multiply_bound hi ac).
rewrite aer_fit_weight_constant divr1 in le.
exists (re (mul b a 0)); split; last exact (le_trans (complex_modulus_real_part_bound _) le).
apply: (aer_fit_integral_carrier (aer_fit_integrated_test integ bc).1)=> z kz.
rewrite (val _ (inside z kz)) (complex_re_scale law).
case: (eqVneq (u (D *: h z)) 0)=> [eqn|ne]; first by rewrite eqn mulr0 mul0r.
by rewrite (agree z kz ne) mulrC.
Qed.
End FitTestCarrier.
