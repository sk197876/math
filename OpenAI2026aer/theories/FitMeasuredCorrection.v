(** OpenAI (2026), Lemma 7.1. The corrected height in the original measure *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMeasuredCorrection.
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
Hypotheses (mass : integrated (fun x => emb (w x)) u)
  (height : forall r, integrated (fun x => emb (w x)*emb (v x r)) (U r)).


(** Source for [aer_fit_measured_reality]: blueprint eq:ce:moment.
    The original mass and every coordinate of the first
    moment are real distributions. *)
Lemma aer_fit_measured_reality :
  star u = u /\ forall r, star (U r) = U r.
Proof.
split.
- apply: (aer_fit_measure_modes_real hm (aer_fit_integrated_frequencies mass)).
  by move=> x; rewrite conjugate_real.
move=> r; apply: (aer_fit_measure_modes_real hm (aer_fit_integrated_frequencies (height r))).
by move=> x; rewrite conjugate_mul !conjugate_real.
Qed.

Variables (g : field) (z : coeff) (A B scale : R).
Local Notation residual := (fun x => v x-vec g (h x)).
Hypotheses (gc : forall r, W Q (g r) A) (rg : forall r, star (g r) = g r)
  (zc : W Q z B) (rz : star z = z)
  (plateau : forall x, V z (h x) != 0 -> w x = scale).

(** Source for [aer_fit_measured_correction]: blueprint eq:ce:moment.
    The new first moment uses the full displacement
    from the corrected graph. Only the smaller cutoff
    remains in the weight. *)
Theorem aer_fit_measured_correction r :
  integrated (fun x => emb (scale*re (V z (h x))*residual x r))
    (mul z (sub (U r) (mul (g r) u))).
Proof.
have pos : (0:int) <= Q by [].
have actual := @aer_fit_integrated_difference R m X action h
  (aer_fit_measure_linear hm) (fun x => emb (w x)) (fun x => emb (v x r))
  u (U r) (g r) z A B mass (height r) (gc r) zc.
move: actual; congr (integrated _ _); apply: funext=> x.
have realz : emb (re (V z (h x))) = V z (h x).
  apply: aer_fit_fixed_scalar; by rewrite -(aer_fit_conjugate_value _ pos zc) rz.
have realg : emb (re (V (g r) (h x))) = V (g r) (h x).
  apply: aer_fit_fixed_scalar; by rewrite -(aer_fit_conjugate_value _ pos (gc r)) (rg r).
rewrite /residual /vec !ffunE !rmorphM rmorphB realz realg.
case: (eqVneq (V z (h x)) 0)=> [eqn|ne]; first by rewrite eqn mulr0 !mul0r.
by rewrite (@plateau x ne) !mulrA [V z _*_]mulrC.
Qed.
End FitMeasuredCorrection.
