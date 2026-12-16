(** OpenAI (2026), Proposition 7.3. Quadratic remainder on a graph patch *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

From Federer Require Import TangentIsometryPartialJacobian OrthogonalMaps InnerNormDifferential.
From OpenAI2026aer Require Import InwardChartRadius BaseDistance.

From Federer Require Import NormedCurveDerivativeUP NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormBoundedBilinearUP InnerCauchy.
From OpenAI2026aer Require Import InwardIsometry.
From Federer Require Import OrthogonalInjectionSpaces.
From OpenAI2026aer Require Import InwardSecondOrder.
From Federer Require Import CriticalManifoldClassLaws RelativeClassUP.
From OpenAI2026aer Require Import TangentRegularity VariationContinuity
  InwardAcceleration InwardGauss InwardSecondProjection.
From Federer Require Import ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousMultilinearBilinearLift
  NormRegularityDerivativeField.
From Federer Require Import NormDifferentialConvexBound NormedPrimitiveCell
  NormOpenDomainLaws NormDifferentialChain NormHigherCurveDerivativeUP.
From Federer Require Import NormDiffeomorphismUP NormDiffeomorphismSourceRestriction.
From Federer Require Import NormDifferentialSubtraction InnerClosedBallConvex
  LipschitzUP NormOpenDomainLaws EuclideanOwnNormCompleteness.
From OpenAI2026aer Require Import InwardGaugeLipschitz.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedChartRemainder.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation H1 := (Hom V V).
Local Notation OV := (@euclidean_operator_norm R n n).
Local Notation G1 := (@euclidean_operator_norm_is_norm R n n).
Local Notation B0 := (@euclidean_inner_product R m).



Variables (A : set X) (psi : E -> V) (M : E -> H).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Local Notation ob r := (@metric_open_ball R X 0 r).
Hypotheses (zero : A 0) (cp : norm_class GN GV A psi 2%N)
  (dm : forall z, A z -> has_norm_differential N NV A psi z (M z)).


(** Source for [aer_glued_chart_remainder]: blueprint ce:center,
    eq:ce:geometry. The radius in the second order estimate can
    be chosen independently of the two arguments in the ball.
    We apply the mean value bound to the difference between the
    chart and its linearisation at the first argument. *)
Theorem aer_glued_chart_remainder :
  exists d L : R, [ /\ 0 < d, 1 <= L, cb d `<=` A &
    forall x y, cb d x -> cb d y ->
    NV (psi y-psi x-M x (y-x)) <= L*N (y-x)^+2 ].
Proof.
have [L [b [lp bp enter _ near]]] := @aer_inward_gauge_lipschitz R E V
  N NV GN GV A psi M zero cp dm.
pose d := b / 4.
have dp : 0 < d by rewrite /d divr_gt0.
have size x (hx : cb d x) : N x <= d.
  by move: hx; rewrite /metric_closed_ball /= (metric_sym (0:X)) inner_metric_distanceE subr0.
have inside x (hx : cb d x) : N x < b by have := size _ hx; rewrite /d; lra.
exists d,L; split=> //; first by move=> x hx; exact (enter _ (inside _ hx)).
move=> x y hx hy.
have nx := size _ hx; have ny := size _ hy.
have diff := @dm x (enter _ (inside _ hx)).
pose r := N (y-x).
pose D0 := @metric_closed_ball R X x r.
have rn : 0 <= r := inner_norm_nonnegative hA _.
have xr : D0 x by rewrite /D0 /metric_closed_ball /= mdistxx.
have yr : D0 y by rewrite /D0 /metric_closed_ball /= metric_sym inner_metric_distanceE lexx.
have ln := le_trans ler01 lp.
have bound z (hz : D0 z) : exists T : H,
    has_norm_differential N NV A (fun s => psi s - M x s) z T /\
    forall v, NV (T v) <= L*r*N v.
  have zx : N (z-x) <= r.
    by move: hz; rewrite /D0 /metric_closed_ball /= metric_sym inner_metric_distanceE.
  have nz : N z < b.
    have a := inner_norm_triangle hA (z-x) x; rewrite subrK in a.
    have h := inner_norm_triangle hA y (-x); rewrite inner_normN in h.
    by rewrite /r in zx; rewrite /d in nx ny; lra.
  have dz := @dm z (enter _ nz).
  have dl := norm_differential_linear GN GV (norm_differential_interior dz)
    (norm_differential_bounded diff).
  exists (M z-M x); split; first exact (norm_differential_subtract GN GV dz dl).
  move=> v; rewrite (linB (hom_eval_linear _)).
  exact (le_trans ((near z x nz (inside _ hx)).2 v)
    (ler_wpM2r (inner_norm_nonnegative hA _) (ler_wpM2l ln zx))).
have le := @norm_differential_convex_bound R E V N NV GN GV A D0
  (fun s => psi s-M x s) (L*r) (@inner_metric_closed_ball_convex R E B0 hA x r)
  (mulr_ge0 ln rn) bound y x yr xr.
have same (i1 i2 i3 i4 : V) : i1-i2-(i3-i4) = i1-i3-(i2-i4).
  by rewrite !opprB !addrA [i1-i2+i4]addrAC [i1-i3+i4]addrAC addrAC.
by rewrite (linB (hom_linear _)) same expr2 mulrA.
Qed.
End GluedChartRemainder.
