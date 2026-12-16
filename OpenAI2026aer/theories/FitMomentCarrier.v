(** OpenAI (2026), Lemma 7.1. Changing the displacement on the carrier *)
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
From OpenAI2026aer Require Import FitMeasureModes FitIntegratedDifference
  FitIntegratedArithmetic FitConjugate FitProjectionComplex FitVector.
From OpenAI2026aer Require Import FitTestCarrier FitMeasuredCorrection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMomentCarrier.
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

Variables (m l : nat) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation Q := ((m+2)%:Z).
Local Notation W := (@aer_fit_wiener R m).
Local Notation V := (@aer_fit_function R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation vec := (@aer_fit_vector R m l).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Local Notation field := ('I_l -> coeff).
Local Notation sub a b := (fun k => a k-b k).
Variables (h : X -> E) (w : X -> R) (v : X -> Y) (u : coeff) (U : field).
Local Notation integrated := (@aer_fit_integrated R m X action h).

Variable K : set X.
Hypothesis carried : mu (~` K) = 0%E.


(** Source for [aer_fit_integrated_carrier]: blueprint eq:ce:moment.
    The values of the weight away from the carrier do not
    affect any of the modulated integrals. *)
Lemma aer_fit_integrated_carrier (f g : X -> C) a :
  integrated f a -> (forall x, K x -> f x = g x) -> integrated g a.
Proof.
move=> [size test] same; split=> // z B zc k.
have [first second] := test z B zc k.
split.
- apply: (@aer_fit_integral_carrier R X mu K hm carried _ _ _ first)=> x kx.
  by rewrite (same x kx).
apply: (@aer_fit_integral_carrier R X mu K hm carried _ _ _ second)=> x kx.
by rewrite (same x kx).
Qed.

Variables (g : field) (z : coeff) (A B scale : R) (v0 : X -> Y).
Hypotheses (mass : integrated (fun x => emb (w x)) u)
  (height : forall r, integrated (fun x => emb (w x)*emb (v x r)) (U r))
  (gc : forall r, W Q (g r) A) (rg : forall r, star (g r) = g r)
  (zc : W Q z B) (rz : star z = z)
  (plateau : forall x, V z (h x) != 0 -> w x = scale)
  (same : forall x, K x -> v x-vec g (h x) = v0 x).

(** Source for [aer_fit_moment_carrier]: blueprint eq:ce:moment.
    The periodic extension of the old graph is needed
    only on the restricted cylinder. *)
Theorem aer_fit_moment_carrier r :
  integrated (fun x => emb (scale*re (V z (h x))*v0 x r))
    (mul z (sub (U r) (mul (g r) u))).
Proof.
have test := @aer_fit_measured_correction R X m l mu hm h w v u U mass height
  g z A B scale gc rg zc rz plateau r.
apply: (aer_fit_integrated_carrier test)=> x kx.
by rewrite (@same x kx).
Qed.
End FitMomentCarrier.
