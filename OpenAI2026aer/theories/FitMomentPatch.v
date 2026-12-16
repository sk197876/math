(** OpenAI (2026), Lemma 7.1. Moment estimates for comparison with a neighbouring fit *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMomentPatch.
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
Variables (l : nat) (h : X -> Y) (D : set X) (scale : R) (c : Y -> R).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Variables (z : coeff) (v : X -> R_n R l).
Local Notation cut := (measure_restrict mu D).
Local Notation local0 := (@aer_fit_integrated R m X (@aer_fit_measure_action R X cut) h).
Local Notation weight := (fun x => emb (scale*c (h x))).
Local Notation height := (fun j (x : X) => emb (scale*re (V z (h x))*v x j)).
Local Notation inside f := (fun x => if `[<D x>] then f x else 0).
Local Notation sub a b := (fun k => a k-b k).


(** Source for [aer_fit_moment_patch]: blueprint eq:ce:overlap.
    The mass and its approximate reciprocal are kept
    in the original coordinates of this fit. The height
    measure is also available in the coordinates of a
    neighbouring fit at the same or half the radius. *)
Definition aer_fit_moment_patch (A B H L M : R) :=
  exists u a e, [ /\ W (-Q) u A, integrated h (inside weight) u,
    W Q a B, W Q e H &
    [ /\ mul z (mul a e) = z, W (-Q) (mul z (sub u a)) L &
      forall j (g : X -> Y) b, pair h g b -> continuous g ->
        exists w, integrated g (inside (height j)) w /\ W (-Q) w M ] ].

Variables (mass : R) (A B H L M : R) (u a e : coeff) (U : 'I_l -> coeff).
Hypotheses (mk : measure_measurable mu D) (hr : is_radon_measure cut)
  (total : cut setT = mass%:E) (compactK : compact D) (carried : cut (~` D) = 0%E)
  (cv : forall j, ct (height j))
  (uc : W (-Q) u A) (src : local0 weight u) (ac : W Q a B) (ec : W Q e H)
  (inv : mul z (mul a e) = z) (low : W (-Q) (mul z (sub u a)) L)
  (moment : forall j, local0 (height j) (U j))
  (gain : forall j, W (-Q) (U j) M).

(** Source for [aer_fit_moment_patch_make]: blueprint eq:ce:overlap.
    First change the frequencies on the compact restriction,
    then extend both measures by zero to the original bundle. *)
Theorem aer_fit_moment_patch_make : aer_fit_moment_patch A B H L (2^+(m+2)*M).
Proof.
have cutm := measure_restrict_is_measure hm D.
exists u,a,e; split=> //.
- apply: (@aer_fit_integrated_extension R X m mu D hm mk h weight _ u src).
  + by move=> x dx; rewrite (asboolT dx).
  by move=> x nx; case: asboolP.
split=> // j g b rel cg.
have [w [gw wc]] := @aer_fit_moment_transfer R X m cut cutm mass D hr total
  compactK carried h g b _ _ _ rel cg (cv j) (moment j) (gain j).
exists w; split=> //.
apply: (@aer_fit_integrated_extension R X m mu D hm mk g (height j) _ w gw).
- by move=> x dx; rewrite (asboolT dx).
by move=> x nx; case: asboolP.
Qed.
End FitMomentPatch.
