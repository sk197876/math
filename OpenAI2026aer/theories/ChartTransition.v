(** OpenAI (2026), Lemma 2.9. A scalar cut-off for the squared
    radius with a bound independent of the inner radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP
  NormHigherCurveDerivativeUP NormDifferentialLinear NormDifferentialLocal
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialArithmetic ContinuousMultilinearUP ContinuousMultilinearSealed
  ScalarUnitCutoffUP ScalarUnitCutoffSealed ScalarUnitCutoffSmooth
  ScalarClassZeroMeasurable RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurvePolynomialDerivatives RealCurveDerivativeAlgebra RealMetricBackground
  NormMetric NormMetricScaleContinuity RealOpenIntervals NormDifferentialLocalMaximum
  ScalarCoefficients TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra
  InnerMetric InnerNorm InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  NormDifferentialBilinearProduct NormDifferentialSubtraction
  NormDifferentialFiniteCalculus NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology MetricClosedBalls
  CoveringFamilyUP EuclideanClosedBallCompact InnerCauchy TraceDefinition TraceCyclic
  HomInnerCoordinates HomInnerTrace OrthonormalFamilies FiniteCoordinates
  EuclideanHomOperator HomSpaceTopology HomNormBound.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile AllardImageVarifoldMaps
  AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import InwardCalculus MeanCutoff GaussianKernel
  GaussianDifferentiation GaussianField GaussianTrace GaussianCutoff ScalarOrder
  SmoothHalfline.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ChartTransition.
Variable R : realType.
Local Notation GA := (scalar_absolute_value_norm R).

(** Source for [aer_transition_profile]: blueprint lt:new-chart-tail.
    Both the value and the derivative are prescribed on the
    two closed half-lines. *)
Lemma aer_transition_profile (C : R) :
  aer_smooth_halfline C ->
  forall a w : R, 0 < w -> exists f df,
    [ /\ allard_slice_smooth f df,
      forall x, 0 <= f x <= 1,
      forall x, x <= a -> f x = 1 /\ df x = 0,
      forall x, a+w <= x -> f x = 0 /\ df x = 0 &
      forall x, `|df x| <= C/w ].
Proof.
move=> profile a w wp.
have [f [df [[valid left right] sf bound]]] := profile a w wp.
exists f,df; split=> //.
- move=> x low; split; first exact (left x low).
  have max0 : exists r : R, 0 < r /\ forall h : R, `|h| < r -> f (x+h) <= f x.
    exists 1; split=> // h _; rewrite (left _ low).
    exact (andP (valid _)).2.
  have zero := norm_differential_local_maximum_zero GA (sf.2 x) max0 1.
  change (1 * df x = 0) in zero.
  by rewrite mul1r in zero.
move=> x high; have zero := right x high; split=> //.
have dx := real_curve_derivative_from_differential (sf.2 x).
have nd := has_real_curve_derivative_subtract
  (real_curve_derivative_from_differential ((@allard_slice_smooth_const R 0).2 x)) dx.
have ge : 0-df x <= 0.
  apply: (aer_decreasing_derivative nd)=> u xu; by rewrite (right _ (le_trans high xu)) zero.
have le : df x <= 0.
  apply: (aer_decreasing_derivative dx)=> u xu; by rewrite (right _ (le_trans high xu)) zero.
lra.
Qed.

(** Source for [aer_transition_width]: blueprint lt:new-chart-tail.
    The gain in the difference of the squares compensates
    for the derivative of the squared radius. *)
Lemma aer_transition_width (r h : R) :
  0 <= r -> 0 < h -> 0 < (r+h)^+2-r^+2 /\ (r+h)*h <= (r+h)^+2-r^+2.
Proof.
move=> rn hp.
have rp : 0 < r+h by lra.
have ph := mulr_gt0 rp hp.
have le : (r+h)*h <= (r+h)^+2-r^+2 by nra.
exact (conj (lt_le_trans ph le) le).
Qed.
(** Source for [aer_transition_derivative]: blueprint lt:new-chart-tail.
    The estimate holds also for a working ball of radius zero. *)
Lemma aer_transition_derivative (C r h z b : R) :
  0 <= C -> 0 <= r -> 0 < h -> 0 <= z -> z <= r+h ->
  `|b| <= C/((r+h)^+2-r^+2) -> 2 * `|b|*z <= 2*C/h.
Proof.
move=> cn rn hp zn le db.
have [wp width] := aer_transition_width rn hp.
apply: (le_trans (ler_pM (mulr_ge0 (ler0n R 2) (normr_ge0 _)) zn
  (ler_wpM2l (ler0n R 2) db) le)).
rewrite ler_pdivlMr //.
have eqn : 2*(C/((r+h)^+2-r^+2))*(r+h)*h =
    (2*C)*((r+h)*h)/((r+h)^+2-r^+2) by ring.
rewrite eqn ler_pdivrMr //.
exact (ler_wpM2l (mulr_ge0 (ler0n R 2) cn) width).
Qed.
End ChartTransition.
