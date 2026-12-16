(** OpenAI (2026), Lemma 7.1. Integration of local modes for a compactly carried measure *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIntegratedMeasure.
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
Variable h : X -> Y.
Hypothesis ch : continuous h.


(** Source for [aer_fit_local_mode_continuous]: blueprint eq:ce:moment.
    Complex multiplication by a fixed scalar preserves the
    regularity needed for continuous integration. *)
Lemma aer_fit_local_mode_continuous z a A :
  W Q a A -> rc (fun x => test z a (h x)).
Proof.
move=> ac.
have le : (2:int) <= Q by rewrite lez_nat leq_addl.
have small := aer_fit_wiener_order le (le_refl _) ac.
have unit : `|1 : R| <= 1 by rewrite normr1.
have smooth := @aer_fit_real_continuous R m R^o abs GA 1 unit _ _
  (aer_fit_wiener_scale z small).
have same : @aer_fit_real_field R m R^o 1 (fun k => z*a k) = test z a.
  apply: funext=> x; change (re (V (fun k => z*a k) x)*1 = re (z*V a x)).
  have pos : 0 <= Q by [].
  by rewrite (aer_fit_value_scale z x pos ac) mulr1.
rewrite same in smooth=> x.
exact (continuous_comp (@ch x) (@aer_scalar_continuous_at R m setT _ (h x) smooth I)).
Qed.

(** Source for [aer_fit_complex_mode_continuous]: blueprint eq:ce:moment.
    Take the two real components of the test on the base. *)
Lemma aer_fit_complex_mode_continuous a A :
  W Q a A -> ct (fun x => V a (h x)).
Proof.
move=> ac; split.
- have same : (fun x => re (V a (h x))) = (fun x => test 1 a (h x))
    by apply: funext=> x; rewrite /test mul1r.
  rewrite same; exact (@aer_fit_local_mode_continuous 1 a A ac).
have same : (fun x => im (V a (h x))) = (fun x => test (-ii) a (h x))
  by apply: funext=> x; rewrite /test mulNr re_neg re_i_mul opprK.
rewrite same; exact (@aer_fit_local_mode_continuous (-ii) a A ac).
Qed.

Variables (mu : set X -> \bar R) (mass : R) (K : set X).
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu) (total : mu setT = mass%:E)
  (compactK : compact K) (carried : mu (~` K) = 0%E).
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation freq := (@aer_fit_frequencies R m X action h).
Local Notation integrated := (@aer_fit_integrated R m X action h).

(** Source for [aer_fit_field_control]: blueprint eq:ce:moment.
    The integrals of the absolute real and imaginary parts
    give a bound for the complex variation. *)
Lemma aer_fit_field_control q :
  ct q -> exists M, 0 <= M /\ aer_fit_control action q M.
Proof.
move=> [cr ci].
have cn : continuous (fun x : line => (`|x| : line)) := norm_continuous.
have norm (u : X -> R) (cu : rc u) : rc (fun x => `|u x|)
  by move=> x; exact (continuous_comp (cu x) (cn _)).
have [a ar] := @compact_carried_continuous_integral_exists R X mu hm hr mass total
  K compactK carried _ (norm _ cr).
have [b bi] := @compact_carried_continuous_integral_exists R X mu hm hr mass total
  K compactK carried _ (norm _ ci).
have high x : N (q x) <= `|re (q x)| + `|im (q x)|.
  by rewrite {1}(complex_decomposition law (q x)); exact: aer_fit_complex_bound.
have bound := aer_fit_measure_control hm (real_total_integral_add hm ar bi) high.
exists `|2*(a+b)|; split; first exact: normr_ge0.
move=> f y d fi dp pt.
exact (le_trans (bound _ _ _ fi dp pt) (ler_wpM2l dp (ler_norm _))).
Qed.

(** Source for [aer_fit_integrated_measure]: blueprint eq:ce:moment.
    A continuous weight on the bundle gives a distribution for
    which the convolution and integration formulas both hold. *)
Theorem aer_fit_integrated_measure q :
  ct q -> exists a, freq q a /\ integrated q a.
Proof.
move=> cq.
have coords i : rc (fun x => h x i).
  by move=> x; exact (continuous_comp (@ch x) (@euclidean_coordinate_continuous R m i _)).
have [a qa] := @aer_fit_field_frequencies R X m mu mass K hm hr total compactK carried
  h q coords cq.
exists a; split=> //.
have [M [mp bound]] := aer_fit_field_control cq.
apply: (@aer_fit_integrated_series R m X action h (aer_fit_measure_linear hm)
  q a M mp bound qa)=> b B bc k.
exact (@aer_fit_field_integral R X mu mass K hm hr total compactK carried _
  (aer_fit_field_product (aer_fit_complex_mode_continuous bc)
    (aer_fit_field_product cq (@aer_fit_field_character R X m h (-k) coords)))).
Qed.
End FitIntegratedMeasure.
