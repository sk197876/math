(** Giusti (2003), section 8.4, p. 274, (8.5).
    A tangential translation preserves measurability and the
    integral of the squared norm on the upper half-space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates EuclideanAdditiveGroup EuclideanLebesgueDimensions InnerProductUP
  InnerNorm PartialFunctionBasic MeasurableFunctionUP MeasurableGraphEquivalence
  MeasureUP MeasureRestriction MeasurePushforward PushforwardMeasurabilityTransfer
  MeasureIntegralUP SummableRealFunctionUP.
From Giusti2003 Require Import TangentialDifferenceIntegration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialTranslation.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation E := (inner_metric_space hX).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Variables (e : E) (t : R).
Hypothesis hE : normal e = 0.
Local Notation shift := (@euclidean_translation R n.+1 (t*:e)).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total f)).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem giusti_8_5_tangential_translate_measurable (T : topologicalType) (f : E -> T) :
  M f -> M (fun x => f (shift x)).
Proof.
move=> hf.
have hMu := @giusti_8_5_tangential_half_space_measure R n e hE t.
have hP : is_measure_measurable_function (measure_pushforward shift mu) (partial_function_total f).
  by rewrite hMu.
have h := @measurable_function_pushforward_precompose R E E T shift mu
  (partial_function_total f) (can_inj (@euclidean_translationK R n.+1 (t*:e))) hP.
apply: (@measurable_function_graph_equivalent R E T mu _ _ _ h)=> x z.
exact: iff_refl.
Qed.

Theorem giusti_8_5_tangential_translate_square (H : lmodType R) (dot : H -> H -> R)
    (hH : is_inner_product dot) (f : E -> inner_metric_space hH) a :
  M f -> I (fun x => (inner_norm hH (f x))^+2) a ->
  M (fun x => f (shift x)) /\ I (fun x => (inner_norm hH (f (shift x)))^+2) a.
Proof.
move=> hf ha; split; first exact: giusti_8_5_tangential_translate_measurable hf.
exact: (@giusti_8_1_tangential_translate_integral R n e hE t _ a ha).
Qed.
End BoundaryTangentialTranslation.
