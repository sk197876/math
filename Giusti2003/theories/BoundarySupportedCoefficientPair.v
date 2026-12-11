(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    The coefficient bound is needed only where the second
    factor of the tested pairing has support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  RealMetricBackground EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms BorelFunctionUP Bilinear.
From Giusti2003 Require Import BoundaryPairingSquareBound BoundaryCoefficientMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySupportedCoefficientPair.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R)).
Variable U : set E.
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Variable A : X -> S_m H R^o 2.
Hypothesis hAB : forall p q, is_borel_function (fun x : E => (elliptic_form_value (A x) p q : RT)).

Theorem giusti_10_1_supported_coefficient_pair_integral (P Q : X -> H) (C a b : R) :
  0 <= C -> (forall x, Q x <> 0 -> (op (A x) <= C%:E)%E) ->
  M P -> M Q -> I (SqH P) a -> I (SqH Q) b ->
  exists c : R, I (fun x => elliptic_form_value (A x) (P x) (Q x)) c /\
    `|c| <= C*Num.sqrt a*Num.sqrt b.
Proof.
move=> hC hA hP hQ hAint hBint.
have hMeas := @giusti_10_3_chart_total_pairing_measurable R m k A hAB U P Q hP hQ.
apply: (@giusti_10_1_pairing_from_square_moments R E H dotH hH mu hm
  P Q _ C a b hC hP hQ hAint hBint hMeas)=> x.
case: (eqVneq (Q x) 0)=> [h0|/eqP h0].
- by rewrite h0 (bil0r (elliptic_form_symmetric_bilinear (A x)).1) normr0 inner_norm0 mulr0.
exact: (@elliptic_form_value_bound R H NH GH (A x) C (hA x h0) (P x) (Q x)).
Qed.
End BoundarySupportedCoefficientPair.
