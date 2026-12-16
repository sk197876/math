(** MK2, Corollary 3.17. Choose a measurable representative
    of the actual derivative of a Lipschitz path. Its speed
    is the norm derivative used in the length formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric EuclideanOwnNormCompleteness
  RealMetricBackground CurveVariationUP LipschitzCurveVariation LipschitzUP
  LipschitzCurveAbsoluteContinuity EuclideanCurveDifferentiability LocallyAbsolutelyContinuousCurve
  NormedCurveDerivativeUP NormedDerivativeBounds BVDerivativeMeasurable MeasurableNormedBasic
  MeasurableNormedFunctionUP MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure
  PartialFunctionExtensionUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachPathVelocity.
Variables (R : realType) (n : nat).
Local Notation hV := (@euclidean_inner_productP R n).
Local Notation NV := (inner_norm hV).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation U := (real_line_metric R).
Local Notation X := (inner_metric_space hV).
Local Notation V := (real_norm_metric_space GV).
Local Notation mu := (@lebesgue_scalar_measure R).

Lemma mk2_lipschitz_path_velocity (f : U -> X) (L : R) :
  @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of X] setT f L ->
  exists v : U -> V,
    is_measurable_normed_function mu (partial_function_total v) /\
    measure_almost_everywhere mu
      [set t | has_normed_curve_derivative NV f t (v t) /\ NV (v t) <= L].
Proof.
move=> hLip.
have hAC := metric_lipschitz_curve_locally_absolute_continuous hLip.
have hExists := euclidean_absolute_continuous_derivative_almost hAC.
pose g (t : U) : V := f t.
have hBound s t : NV (g s-g t) <= L*`|s-t| := hLip.2 s t Logic.I Logic.I.
have hVar := @lipschitz_curve_locally_finite_variation R [the metricType R of V] g L hBound.
have hMeas := @normed_bv_derivative_measurable R _ NV GV g
  (@euclidean_own_norm_complete R n) hVar hExists.
have [v [hv [_ hVM]]] := measurable_normed_total_representative
  (lebesgue_scalar_is_measure R) hMeas.
exists v; split; first exact hVM.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hExists).
move=> t [w hw].
have hvEq : v t=w := hv t w hw.
change (has_normed_curve_derivative NV f t (v t) /\ NV (v t)<=L).
rewrite hvEq; split; first exact hw.
exact: (@normed_curve_derivative_lipschitz_bound R _ NV GV g L t w hBound hw).
Qed.
End ReachPathVelocity.
