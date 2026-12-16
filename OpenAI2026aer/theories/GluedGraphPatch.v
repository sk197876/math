(** OpenAI (2026), Proposition 7.3. A uniform tube over the comparison graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import InnerNearestUP TensorUP Hom Bilinear RealNormUP NormDifferentialUP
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
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedGraphPatch.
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




Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V) (r : R).
Local Notation cb := (@metric_closed_ball R X 0 r).
Local Notation ob := (@metric_open_ball R X 0 r).
Local Notation T := (psi @` ob : set Y).
Local Notation W0 := (W `&` (phi @^-1` ob) : set Y).
Local Notation b := (psi 0).
Local Notation p := (@federer1959_nearest_point R n (closure T)).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi 2%N)
  (rp : 0 < r) (sub : cb `<=` A)
  (proj : forall y z, N (phi y-phi z) <= NV (y-z))
  (lip : @is_metric_lipschitz_bound R X Y cb psi 2).


(** Source for [aer_glued_graph_patch]: blueprint ce:center and
    st:setting. The smaller graph is relatively open. Its inverse
    is the horizontal projection. *)
Lemma aer_glued_graph_patch :
  [ /\ open W0, T = S `&` W0,
    (forall x y, cb x -> cb y -> N (x-y) <= NV (psi x-psi y)) &
    forall y, T y -> NV (y-b) <= 2*r ].
Proof.
have oo := @metric_open_ball_open R X 0 r.
have co : ob `<=` cb by move=> x ox; exact (ltW ox).
have [ow same _ _] := @aer_inward_geodesic_patch R m n S W A phi psi chart
  ob cb T oo co sub erefl.
split=> //.
- move=> x y cx cy.
  have le := proj (psi x) (psi y).
  by rewrite (norm_coordinate_cancel chart (@sub _ cx))
    (norm_coordinate_cancel chart (@sub _ cy)) in le.
move=> _ [x ox <-].
have c0 : cb 0 by rewrite /metric_closed_ball /= mdistxx ltW.
have le := lip.2 _ _ (co _ ox) c0.
rewrite !inner_metric_distanceE subr0 in le.
apply: (le_trans le); apply: ler_wpM2l; first by rewrite ler0n.
by have h := co _ ox; rewrite /metric_closed_ball /= (metric_sym (0:X)) inner_metric_distanceE subr0 in h.
Qed.

Variables (M : E -> H) (L : R).
Hypotheses (dm : forall z, A z -> has_norm_differential N NV A psi z (M z))
  (lp : 0 < L)
  (rem : forall a c, cb a -> cb c -> NV (psi c-psi a-M a (c-a)) <= L*N (c-a)^+2).

(** Source for [aer_glued_graph_tangent]: blueprint ce:center.
    The differential of the original chart takes its values
    in the tangent space to the smaller graph. *)
Lemma aer_glued_graph_tangent a :
  ob a -> forall v, norm_tangent_cone NV T (psi a) (M a v).
Proof.
move=> oa v.
have [ow same _ _] := aer_glued_graph_patch.
have aa := @sub a (ltW oa).
have point : T (psi a) by exists a.
rewrite same in point *.
rewrite (@aer_inward_open_tangent R n S W0 ow (psi a) point.2).
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have [C dc] := (@norm_class_firstP R V E NV N GV GN W phi).1 cf.
have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M
  (fun _ wy => norm_class_one_differential dc wy) dm a aa.
by rewrite image; exists v.
Qed.

Variables (d k : R).
Local Notation U := (@metric_open_ball R Y b d).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).

(** Source for [aer_glued_graph_tube]: blueprint ce:center,
    eq:ce:geometry. The height is at most the distance to the
    centre. A single ambient ball therefore suffices both for
    uniqueness of nearest points and for the tube bound. *)
Theorem aer_glued_graph_tube :
  2*d <= r -> L*d <= 1/16 -> 2*k*d <= 1 ->
  @is_euclidean_submanifold R n m 2 S -> 0 <= k ->
  (forall y, T y -> forall f, @is_local_second_fundamental_form R n T y f ->
    (sf (norm_tangent_cone NV T y) f <= k%:E)%E) ->
  @aer_nearest_tube R n m T U k /\ @is_metric_lipschitz_bound R Y Y U p 64.
Proof.
move=> dr dl dk surface kn bound.
have [ow eqn rev _] := aer_glued_graph_patch.
have [unp range high] := @aer_glued_nearest R m n psi M r L rp lp lip rev
  aer_glued_graph_tangent rem.
have o0 : ob 0 by rewrite /metric_open_ball /= mdistxx.
have inside x (ux : U x) : NV (x-b) < d.
  by move: ux; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have enter x (ux : U x) : @aer_glued_projection_domain R m n psi r L x.
  have low := inside _ ux.
  exists 0; split=> //.
  split; first by rewrite inner_norm0; lra.
  apply: lt_le_trans _ dl.
  by rewrite (ltr_pM2l lp).
split; last by split; [exact high.1 | move=> x y ux uy; exact (high.2 x y (enter _ ux) (enter _ uy))].
constructor=> //.
- by rewrite eqn; exact (aer_open_submanifold surface ow).
- exact (@metric_open_ball_open R Y b d).
- by move=> x ux; exact (unp _ (enter _ ux)).
- by move=> x ux; exact (range _ (enter _ ux)).
move=> x ux.
have near := (federer1959_nearest_point_specification (unp _ (enter _ ux))).1.
have point : T b by exists 0.
have le := le_trans (inner_nearest_minimal_law near (subset_closure point)) (ltW (inside _ ux)).
exact (le_trans (ler_wpM2l (mulr_ge0 (ler0n R 2) kn) le) dk).
Qed.
End GluedGraphPatch.
