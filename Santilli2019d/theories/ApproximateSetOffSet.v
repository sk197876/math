(** Santilli (2019), Theorem 5.6, p. 1045. Outside the
    original measurable set, approximate differentiability points
    are null by the positive lower density in Theorem 3.14. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HausdorffMeasure HausdorffRestrictedDensity MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MetricDensities PartialFunctionUP.
From Santilli2019d Require Import ApproximateSetDifferentiability ApproximateTangentTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateSetOffSet.
Variables (R : realType) (n m k : nat) (alpha : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation H := (@hausdorff_measure R X m).
Variable A : set X.

Theorem santilli_5_6_approximate_differentiability_off_set_null :
  measure_measurable H A -> (H A < +oo)%E ->
  H ([set a | @santilli_3_8_at_dimension R n m k alpha A a] `\` A) = 0%E.
Proof.
move=> measurable_A finite_A.
have measure_H := @hausdorff_measure_is_measure R X m.
have negligible := @finite_hausdorff_off_set_density_zero R X m A measurable_A finite_A.
apply: (@measure_null_subset R X H measure_H _ _ _ negligible).
move=> a [[m0 [k0 [alpha_range [T [m_n [P candidate]]]]]] outside].
split; first exact outside.
move=> [_ zero_lower].
have [_ _ _ mass _] := candidate.
have positive := @santilli_3_14_centred_lower_density R n m T ((fun z : X => (z-a:X)) @` A) mass.
by rewrite -(@santilli_3_14_translate_lower_density R n m A a) zero_lower ltxx in positive.
Qed.

End ApproximateSetOffSet.
