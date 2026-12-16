(** OpenAI (2026), Lemma 7.1. The real first moment against a compact test *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitTestMoment.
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
Variables (m : nat) (mu : set X -> \bar R) (mass : R) (K : set X).
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu) (total : mu setT = mass%:E)
  (compactK : compact K) (carried : mu (~` K) = 0%E).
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


(** Source for [aer_fit_test_moment]: blueprint eq:ce:moment.
    Use the real part of the Fourier action. The cutoff on
    the displacement may be removed on the support of the
    test. *)
Theorem aer_fit_test_moment (h : X -> E) f a M B u (w : X -> R) :
  1 <= D -> 74/D < pi/2 -> test u ->
  0 <= M -> aer_fit_control action f M ->
  aer_fit_frequencies action h f a -> W (-Q) a B ->
  (forall z, f z != 0 -> cube (h z)) ->
  aer_fit_complex_field f -> rc (fun z => u (D *: h z)) ->
  (forall z, u (D *: h z) != 0 -> re (f z) = w z) ->
  exists I, int (fun z => w z*u (D *: h z)) I /\ `|I| <= price*B.
Proof.
move=> large room uc mp ctrl freq ac inside field test0 agree.
have product := aer_fit_field_product (aer_fit_field_scalar test0) field.
have [y value] := @aer_fit_field_integral R X mu mass K hm hr total compactK carried
  _ product.
have le := @aer_fit_physical_estimate R m D X action h f a M B u y large room uc
  (aer_fit_measure_linear hm) mp ctrl freq ac inside value.
exists (re y); split; last exact (le_trans (complex_modulus_real_part_bound _) le).
have same : (fun z => w z*u (D *: h z)) =
    (fun z => re (emb (u (D *: h z))*f z)).
  apply: funext=> z; rewrite (complex_re_scale law).
  case: (eqVneq (u (D *: h z)) 0)=> [eqn|ne]; first by rewrite eqn mulr0 mul0r.
  by rewrite (agree z ne) mulrC.
by rewrite same; exact value.1.
Qed.
End FitTestMoment.
