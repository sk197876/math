(** OpenAI (2026), Proposition 7.4. Metric estimates near an isometric differential *)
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
From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChartLipschitz.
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


Variables (A : set X) (psi : E -> V) (L : H).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Hypotheses (cp : norm_class GN GV A psi 1%N) (zero : A 0)
  (d0 : has_norm_differential N NV A psi 0 L) (iso : forall v, NV (L v) = N v).


(** Source for [aer_inward_chart_deviation]: blueprint ce:weights.
    On a small closed ball the difference between the
    parametrisation and its linear part has arbitrarily
    small Lipschitz constant. *)
Lemma aer_inward_chart_deviation (e : R) :
  0 < e -> exists r : R, [ /\ 0 < r, cb r `<=` A,
    (forall x, cb r x -> forall M, has_norm_differential N NV A psi x M ->
      forall v, NV ((M-L) v) <= e*N v) &
    forall x y, cb r x -> cb r y ->
      NV (psi x - psi y - L (x-y)) <= e*N (x-y) ].
Proof.
move=> ep.
have [M dm] := (@norm_class_firstP R E V N NV GN GV A psi).1 cp.
have init := norm_differential_unique GN GV (norm_class_one_differential dm zero) d0.
have [d [dp near]] := norm_class_one_continuity dm zero ep.
have [b [bp room]] := norm_differential_interior d0.
pose r := Num.min d b / 2.
have rp : 0 < r by rewrite /r divr_gt0 // lt_min dp bp.
have size x (hx : cb r x) : N x < d /\ N x < b.
  have le : N x <= r.
    by move: hx; rewrite /metric_closed_ball /= (metric_sym (0:X)) inner_metric_distanceE subr0.
  have lim : N x < Num.min d b by rewrite /r in le rp; lra.
  by move: lim; rewrite lt_min=> /andP.
have inside : cb r `<=` A.
  by move=> x hx; have := room _ (size _ hx).2; rewrite add0r.
have small x (hx : cb r x) v : NV ((M x-L) v) <= e*N v.
  have ax : A (0+x) by rewrite add0r; exact (inside _ hx).
  by have := near _ ax (size _ hx).1 v; rewrite add0r init.
exists r; split=> //.
- move=> x hx F df.
  rewrite (norm_differential_unique GN GV df (norm_class_one_differential dm (inside _ hx))).
  exact (small _ hx).
move=> x y hx hy.
have bound z (hz : cb r z) : exists T : H,
    has_norm_differential N NV A (fun x => psi x - L x) z T /\
    forall v, NV (T v) <= e*N v.
  have dz := norm_class_one_differential dm (inside _ hz).
  have dl := norm_differential_linear GN GV (norm_differential_interior dz)
    (norm_differential_bounded d0).
  exists (M z-L); split; first exact (norm_differential_subtract GN GV dz dl).
  exact (small _ hz).
have le := @norm_differential_convex_bound R E V N NV GN GV A (cb r)
  (fun x => psi x - L x) e (@inner_metric_closed_ball_convex R E B0 hA 0 r)
  (ltW ep) bound x y hx hy.
have same (i1 i2 i3 i4 : V) : i1-i2-(i3-i4) = i1-i3-(i2-i4).
  by rewrite !opprB !addrA [i1-i2+i4]addrAC [i1-i3+i4]addrAC addrAC.
by rewrite (linB (hom_linear _)) same.
Qed.

Variables (S W : set Y) (phi : V -> E).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.

(** Source for [aer_inward_chart_lipschitz]: blueprint ce:weights.
    Choose the radius so that the differential differs from the
    isometry by at most one half. Both the chart and its inverse
    then have Lipschitz constant at most two on the smaller patch. *)
Theorem aer_inward_chart_lipschitz :
  exists r : R, [ /\ 0 < r, cb r `<=` A,
    @is_metric_lipschitz_bound R X Y (cb r) psi 2 &
    @is_metric_lipschitz_bound R Y X (psi @` cb r) phi 2 ].
Proof.
have two : 0 < (2:R) by rewrite ltr0n.
have [r [rp sub _ err]] := aer_inward_chart_deviation (divr_gt0 ltr01 two).
have bound x y (hx : cb r x) (hy : cb r y) :
    `|NV (psi x - psi y) - N (x-y)| <= 1/2*N (x-y).
  have le := le_trans (inner_norm_reverse_triangle hB _ _) (err _ _ hx hy).
  by rewrite iso in le.
exists r; split=> //.
- split; first exact (ltW two).
  move=> x y hx hy; rewrite !inner_metric_distanceE.
  move: (bound _ _ hx hy); rewrite ler_norml=> /andP[_ high].
  by have := inner_norm_nonnegative hA (x-y); lra.
split; first exact (ltW two).
move=> _ _ [x hx <-] [y hy <-].
rewrite (norm_coordinate_cancel chart (sub _ hx)) (norm_coordinate_cancel chart (sub _ hy))
  !inner_metric_distanceE.
by move: (bound _ _ hx hy); rewrite ler_norml=> /andP[low _]; lra.
Qed.
End InwardChartLipschitz.
