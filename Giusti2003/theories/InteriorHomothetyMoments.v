(** Giusti (2003), section 10.2, (10.35).
    The quadratic moment transforms by the volume factor and
    the square of the amplitude factor under a homothety. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerProductUP InnerMetric InnerNorm InnerNormInequalities Hom HilbertFormCompactness
  NormMetricScaleContinuity BorelFunctionBasic MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP SummableRealArithmetic.
From Giusti2003 Require Import BoundaryHomothetyMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHomothetyMoments.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Variable t : R.
Hypothesis ht : 0 < t.
Local Lemma inverse_dilation_positive : 0 < t^-1.
Proof. by rewrite invr_gt0. Qed.
Local Notation htInv := inverse_dilation_positive.
Local Notation tau := (fun x : E => (t*:x : E)).
Local Notation scale := ((t^+m)^-1).
Variable U : set E.
Local Notation P := (tau @^-1` U).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).

Lemma giusti_10_35_dilated_signed_integral (f : E -> R) b :
  I U f b -> I P (fun x => f (tau x)) (scale*b).
Proof.
move=> hf.
have h := @giusti_10_7_dilation_integral R n t^-1 htInv U f b hf.
by rewrite invrK exprVn in h.
Qed.

Variables (V : lmodType R) (dot : V -> V -> R).
Hypothesis hV : is_inner_product dot.
Local Notation T := (inner_metric_space hV).
Local Notation N := (inner_norm hV).
Local Notation M W f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation Q W f b := (M W f /\ I W (fun x => (N (f x))^+2) b).

Theorem giusti_10_35_dilated_quadratic_moment (f : E -> V) b c :
  Q U f b -> Q P (fun x => c*:f (tau x)) (c^+2*(scale*b)).
Proof.
move=> [hf hI].
have hM := @giusti_10_7_dilation_measurable R n t^-1 htInv U T f hf.
rewrite invrK in hM.
split.
- have hC : continuous (fun y : T => (c*:y : T)).
    apply: (@metric_fixed_lipschitz_continuous R T T _ (Num.norm c) (normr_ge0 _))=> x y.
    by rewrite !inner_metric_distanceE -scalerBr inner_normZ.
  exact: (@measurable_total_borel_postcomposition R E T T (mu P) (hm P) _ _ hM
    (continuous_borel_function hC)).
have hP := @giusti_10_35_dilated_signed_integral (fun x => (N (f x))^+2) b hI.
have hS := @real_total_integral_scale R E (mu P) (hm P) _ _ (c^+2) hP.
apply: (measure_integral_graph_equivalent _ hS)=> x z.
by rewrite !real_total_integrand_graph inner_normZ exprMn -normrX (ger0_norm (sqr_ge0 _)).
Qed.
End InteriorHomothetyMoments.
