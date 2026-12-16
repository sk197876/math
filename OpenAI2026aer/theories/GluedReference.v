(** OpenAI (2026), Proposition 7.3. The reference surface and its neighbourhood of unique projection *)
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
From MK2 Require Import ShapeOperatorContraction.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import NearestTube ChartCoordinates ChartRestriction
  InwardDistancePatch InwardOpenSurface GluedNearestPoint.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InwardChartLipschitz GluedChartRemainder
  GluedOpenPatch GluedRoom GluedCurvature GluedGraphPatch TiltBlock
  TubeTilt MeanField RelativeDerivative LiftCurvature.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedReference.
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





Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V) (L0 : H).
Local Notation b := (psi 0).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Local Notation ob r := (@metric_open_ball R X 0 r).
Local Notation patch r := (psi @` (ob r) : set Y).
Local Notation nb r := (W `&` (phi @^-1` ob r) : set Y).
Local Notation ball d := (@metric_open_ball R Y b d).
Local Notation G := (projection_grassmann R n m).
Local Notation Q S0 := (@allard_finite_tangent_projector R n m S0).
Local Notation J0 := (Hom V H1).
Variables (Xi : V -> J0) (D : V -> H1) (H0 : G).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi 2%N)
  (zero : A 0) (origin : has_norm_differential N NV A psi 0 L0)
  (iso : forall v, NV (L0 v) = N v)
  (proj : forall y z, N (phi y-phi z) <= NV (y-z))
  (surface : @is_euclidean_submanifold R n m 2 S)
  (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (der : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (horizontal : Q S b = set_val H0).


(** Source for [aer_glued_reference]: blueprint ce:center and
    st:setting. First choose the graph patch, controlling its
    curvature and its tangent planes. Then fix the upper bound
    for the radius of the ambient ball. The patch can later be
    reduced by restricting entire fibres of the projection. *)
Theorem aer_glued_reference :
  exists r k e, [ /\ 0 < r, 0 < e, 2*e <= r,
    [ /\ cb r `<=` A, @is_metric_lipschitz_bound R X Y (cb r) psi 2 &
      is_norm_coordinate_system GV GN (patch r) (nb r) (ob r) phi psi 2%N ] &
    [ /\ @is_euclidean_submanifold R n m 3 (patch r),
      @aer_reference_tensor R n m (patch r) Xi,
      @aer_tangential_derivative R n m (patch r) (aer_mean_field Xi) D,
      @aer_tensor_derivative_bound R n (patch r) k Xi &
      forall d, 0 < d <= e ->
        exists tube : @aer_nearest_tube R n m (patch r) (ball d) k,
          forall y, forall sy : patch r y,
            aer_tilt (aer_tangent_plane (aer_tube_manifold tube) sy) H0 <= 1/32 ] ].
Proof.
have sb : S b := (norm_coordinate_backward_membership chart zero).1.
have [a [k [ap kp bound]]] :=
  @aer_glued_curvature_bound R n m S Xi surface high tensor b sb.
have [c [cp slope]] := @aer_glued_tilt R n m b S surface sb H0 horizontal.
have reg := norm_coordinate_class_backward chart.
have [s [sp sa forward _]] := @aer_inward_chart_lipschitz R m n A psi L0
  (norm_class_lower (leqnSn 1) reg) zero origin iso S W phi chart.
have [F [M [_ _ _ dm]]] := @aer_chart_derivatives R m n S W A phi psi chart.
have [u [L [up lp _ rem]]] := @aer_glued_chart_remainder R m n A psi M zero reg dm.
pose r := Num.min s (Num.min u (Num.min (a/4) (c/4))).
have rp : 0 < r by rewrite /r !lt_min sp up !divr_gt0.
have [rs ru ra rc] : [ /\ r <= s, r <= u, r <= a/4 & r <= c/4 ].
  by split; rewrite /r !ge_min !lexx ?orbT.
have cs : cb r `<=` cb s by move=> x hx; exact (le_trans hx rs).
have cu : cb r `<=` cb u by move=> x hx; exact (le_trans hx ru).
have ca := subset_trans cs sa.
have lip : @is_metric_lipschitz_bound R X Y (cb r) psi 2.
  by split; [exact forward.1 | move=> x y cx cy; exact (forward.2 _ _ (cs _ cx) (cs _ cy))].
have [ow same _ size] := @aer_glued_graph_patch R m n S W A phi psi r chart rp ca proj lip.
have [regular conv] :
    @is_euclidean_submanifold R n m 2 (patch r) /\ @is_euclidean_submanifold R n m 3 (patch r).
  by rewrite same; split; exact: aer_open_submanifold.
have [xi dd] : @aer_reference_tensor R n m (patch r) Xi /\
    @aer_tangential_derivative R n m (patch r) (aer_mean_field Xi) D.
  rewrite same; exact (@aer_glued_restrict_fields R n m S Xi D surface tensor der (nb r) ow).
have inc : patch r `<=` S by rewrite same; exact: subIsetl.
have small y (ty : patch r y) : NV (y-b) < a /\ NV (y-b) < c.
  by have le := size y ty; split; lra.
have [form cap] := bound (patch r) inc (fun y ty => (small y ty).1) regular xi.
have tilt y (ty : patch r y) : Q (patch r) y = Q S y.
  apply: (@aer_glued_projector R n m S surface (patch r) y regular (inc y ty) ty).
  rewrite same in ty *; exact (@aer_inward_open_tangent R n S (nb r) ow y ty.2).
have pos := lt_le_trans ltr01 kp.
have pl := lt_le_trans ltr01 lp.
have two : 0 < (2:R) by rewrite ltr0n.
have pos2 := mulr_gt0 two pos.
pose e := Num.min (r/2) (Num.min (1/16/L) (1/(2*k))).
have ep : 0 < e by rewrite /e !lt_min !divr_gt0.
have er : 2*e <= r by rewrite mulrC -ler_pdivlMr // /e ge_min lexx.
have el : L*e <= 1/16 by rewrite mulrC -ler_pdivlMr // /e !ge_min lexx orbT.
have ek : 2*k*e <= 1 by rewrite mulrC -ler_pdivlMr // /e !ge_min lexx !orbT.
exists r,k,e; split=> //.
- split=> //.
  have co : ob r `<=` cb r by move=> x ox; exact (ltW ox).
  have [_ _ _ ch] := @aer_inward_geodesic_patch R m n S W A phi psi chart
    (ob r) (cb r) (patch r) (@metric_open_ball_open R X 0 r) co ca erefl.
  exact ch.
split=> // d /andP[dp de].
have [tube _] := @aer_glued_graph_tube R m n S W A phi psi r chart rp ca proj lip M L
  dm pl (fun x y cx cy => rem _ _ (cu _ cx) (cu _ cy)) d k
  (le_trans (ler_wpM2l (ltW two) de) er) (le_trans (ler_wpM2l (ltW pl) de) el)
  (le_trans (ler_wpM2l (ltW pos2) de) ek) surface (ltW pos) form.
exists tube=> y ty.
have low := slope _ (inc y ty) (small _ ty).2.
by rewrite /aer_tilt aer_tangent_planeE (tilt y ty); rewrite /aer_tilt aer_tangent_planeE in low.
Qed.
End GluedReference.
