(** OpenAI (2026), Proposition 7.4. A function constant on a ray *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRayConstant.
Variables (R : realType) (E : lmodType R) (N : E -> R) (GN : is_real_norm N).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (A : set E) (x : E) (f : E -> R^o).
Local Notation C := (@scalar_coefficient_linear_map R E x).
Local Notation U := [set t : R^o | setT t /\ A (C t)].
Local Notation F := (fun t => f (C t)).
Local Notation seg := [set t : R^o | 0 <= t <= 1].
Hypothesis der : forall t, seg t -> exists L : Hom E R^o,
  has_norm_differential N abs A f (t *: x) L /\ (0 < t -> L x = 0).


(** Source for [aer_inward_ray_derivative]: blueprint ce:weights. *)
Lemma aer_inward_ray_derivative t :
  seg t -> exists L : Hom R^o R^o, has_norm_differential abs abs U F t L /\
    (0 < t -> forall v, L v = 0).
Proof.
move=> ht; have [D [dd dx]] := @der _ ht.
have dc := norm_differential_linear GA GN (norm_full_domain_interior abs t)
  (scalar_coefficient_linear_bound GN x).
exists (hom_comp D C); split; first exact (norm_differential_chain GA GN GA dc dd).
move=> tp v; change (D (v *: x) = 0).
by rewrite (linZ (hom_linear D)) (dx tp) scaler0.
Qed.

(** Source for [aer_inward_ray_constant]: blueprint ce:weights.
    The radial derivative may be computed only away from the
    origin. Integrate first on the segments from tx to x and
    then use continuity at zero. *)
Theorem aer_inward_ray_constant : f x = f 0.
Proof.
have eqn t (ht : 0 < t <= 1) : F t = f x.
  move: ht=> /andP[tp t1].
  have bound s (hs : t <= s <= 1) :
      exists L : Hom R^o R^o, has_norm_differential abs abs U F s L /\
        forall v, `|L v| <= 0* `|v|.
    move: hs=> /andP[ts s1]; have sp := lt_le_trans tp ts.
    have hi : seg s by rewrite /= (ltW sp).
    have [L [dl nil]] := aer_inward_ray_derivative hi.
    exists L; split=> // v; by rewrite (nil sp v) normr0 mul0r.
  have low : t <= t <= 1 by rewrite lexx.
  have high : t <= 1 <= (1:R) by rewrite lexx andbT.
  have le := @norm_differential_convex_bound R R^o R^o abs abs GA GA U
    (fun s => t <= s <= 1) F 0 (@scalar_closed_interval_inner_convex R t 1)
    (lexx _) bound t 1 low high.
  change (is_true (`|F t - f (1 *: x)| <= 0* `|t-1|)) in le.
  by move: le; rewrite scale1r mul0r normr_le0 subr_eq0=> /eqP.
have z : seg 0 by rewrite /= lexx ler01.
have [L [dl _]] := aer_inward_ray_derivative z.
case: (eqVneq (f x) (f 0))=> // neq.
have ep : 0 < `|f x - f 0| by rewrite normr_gt0 subr_eq0.
have [r [rp near]] := norm_differential_continuous_at GA dl ep.
pose t := Num.min (r/2) 1.
have tp : 0 < t by rewrite /t lt_min ltr01 divr_gt0.
have t1 : t <= 1 by rewrite /t ge_min lexx orbT.
have tr : `|t| < r.
  by rewrite (ger0_norm (ltW tp)) /t gt_min; apply/orP; left; lra.
have unit : 0 < t <= 1 by rewrite tp.
have [J [dj _]] := @aer_inward_ray_derivative t (introT andP (conj (ltW tp) t1)).
have inside := norm_domain_interior_member GA (norm_differential_interior dj).
have domain : U (0+t) by rewrite add0r.
have bad := near _ domain tr; rewrite add0r eqn // in bad.
change (is_true (`|f x - f (0 *: x)| < `|f x - f 0|)) in bad.
by rewrite scale0r ltxx in bad.
Qed.
End InwardRayConstant.
