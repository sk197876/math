(** OpenAI (2026), Proposition 7.4. The metric in a chart of geodesics *)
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
From OpenAI2026aer Require Import InwardChartComposition InwardRayGauss
  InwardCurveVelocity InwardCurveNormal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRayChart.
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

Local Notation C := (@scalar_coefficient_linear_map R E).
Local Notation J0 := [set t : R^o | 0 < t < 1].
Local Notation deriv := (@has_norm_differential R R^o E abs N J0).
Local Notation diff := (@has_norm_differential R R^o V abs NV J0).

Variables (S W : set Y) (phi : V -> E) (g : E -> V) (r : R).
Local Notation ball := [set x | N x < r].
Local Notation half := [set x | N x < r/2].
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Hypotheses (chart : is_norm_coordinate_system GV GN S W ball phi g 2%N)
  (surface : @is_euclidean_submanifold R n m 2 S).


(** Source for [aer_inward_geodesic_pair]: blueprint ce:weights.
    Projecting onto the tangent plane does not change the
    pairing with a derivative of the parametrisation. *)
Lemma aer_inward_geodesic_pair (P : E -> H) :
  (forall z, ball z -> has_norm_differential N NV ball g z (P z)) ->
  forall z, ball z -> forall w v,
    B (tau (g z) v) (P z w) = B v (P z w).
Proof.
move=> dp z inside w v.
have [L [M [_ _ dl _]]] := aer_chart_derivatives chart.
have [_ _ image] := @aer_chart_tangent R m n S W ball phi g chart L P dl dp z inside.
have [sy _] := norm_coordinate_backward_membership chart inside.
have fixw : tau (g z) (P z w) = P z w.
  apply: (height_projector_fixed surface sy).
  by rewrite image; exists w.
have sym0 := orthogonal_projector_symmetric
  (projection_grassmannP (aer_tangent_plane surface sy)).
by rewrite -(@aer_tangent_planeE R n m S (g z) surface sy) sym0 aer_tangent_planeE fixw.
Qed.

Variables (A : set E) (f : E -> V) (M : E -> H) (D : E -> Hom E H).
Local Notation full := (@has_norm_differential R R^o E abs N setT).
Hypotheses (rp : 0 < r)
  (df : forall z, A z -> has_norm_differential N NV A f z (M z))
  (dm : forall z, A z -> has_norm_differential N ON A M z (D z))
  (curves : forall v, ball v -> exists x u a : R -> E, forall t, 0 <= t <= 1 ->
    [ /\ f (x t) = g (t *: v), A (x t), full x t (C (u t)),
      full u t (C (a t)) &
      M (x t) (a t) = - tau (f (x t)) (D (x t) (u t) (u t)) ]).
Variable L : H.
Hypotheses (origin : has_norm_differential N NV ball g 0 L)
  (iso : forall x, NV (L x) = N x).

(** Source for [aer_inward_ray_metric]: blueprint ce:weights.
    The metric pairs a radial vector and an arbitrary vector
    exactly as the Euclidean scalar product does. *)
Theorem aer_inward_ray_metric :
  exists P : E -> H, [ /\ P 0 = L,
    (forall x, ball x -> has_norm_differential N NV ball g x (P x)) &
    forall x, half x -> forall w, B (P x x) (P x w) = B0 x w ].
Proof.
have [_ [P [_ cp _ dp]]] := aer_chart_derivatives chart.
have at0 : ball 0 by rewrite /= (real_seminorm_zero GN.1).
have init := norm_differential_unique GN GV (dp _ at0) origin.
have diag x : B (P 0 x) (P 0 x) = B0 x x
  by rewrite init -(inner_norm_sqr hB) -(inner_norm_sqr hA) iso.
have [K dk] := (@norm_class_firstP R E H N ON GN GO ball P).1 cp.
have der x (bx : ball x) := norm_class_one_differential dk bx.
have pair := aer_inward_geodesic_pair dp.
have orth := @aer_inward_curve_half R m n A r f g M P D K tau df dm dp der pair curves.
have sub : half `<=` ball by move=> z; rewrite /=; move: rp; lra.
have domain z (hz : half z) : norm_domain_interior N half z.
  have h := @norm_open_ball_domain_interior R E N GN 0 (r/2) z (ltac:(by rewrite subr0)).
  have eqn : (fun y => is_true (N (y-0) < r/2)) = half by apply: funext=> y; rewrite subr0.
  by rewrite eqn in h.
have diff z (hz : half z) := norm_differential_restrict sub (domain _ hz) (der z (sub _ hz)).
have ray z (hz : half z) t (ht : 0 <= t <= 1) : half (t *: z) :=
  @aer_inward_curve_ball R m (r/2) z t hz ht.
have sym0 z (hz : half z) := @aer_second_symmetric R E V N NV GN GV ON (op m n)
  ball g P z (K z) dp (der z (sub _ hz)).
exists P; split=> //.
exact (@aer_inward_ray_gauss R m n half P K diff ray diag orth
  (fun z hz u v => sym0 z hz v u)).
Qed.
End InwardRayChart.
