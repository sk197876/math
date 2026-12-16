(** OpenAI (2026), Lemma 8.1. Comparison with the ambient distance. *)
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

From MK2 Require Import HeightProjectorPairings.
From OpenAI2026aer Require Import NearestTube.
From Federer Require Import NormOpenPreimage NormLinearDomainLaws NormClassZeroTopology
  InnerNormTopologyAdapters InnerConvex MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InwardDistance InwardCorrection ChartRestriction.
From Federer Require Import NormDifferentialConvexBound.
From OpenAI2026aer Require Import InwardDistancePatch InwardCompactBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDistanceBounds.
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
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (D Q : set X) (T : set Y).
Hypotheses (od : open D) (zero : D 0) (dq : D `<=` Q) (cq : compact Q)
  (qa : Q `<=` A) (img : psi @` D = T).
Local Notation W0 := (W `&` (phi @^-1` D)).
Local Notation rho := (fun y => N (phi y)).
Local Notation s := (fun y => (rho y)^+2).
Local Notation Tan := (norm_tangent_cone NV T).
Hypothesis convex : is_inner_convex Q.
Local Notation B0 := (@euclidean_inner_product R m).


(** Source for [aer_inward_geodesic_comparison]: blueprint ce:weights.
    Bound the derivative of the chart on a compact convex
    neighbourhood of the smaller patch. *)
Lemma aer_inward_geodesic_comparison :
  exists L : R, 0 < L /\ forall y, T y -> NV (y-psi 0) <= L*rho y.
Proof.
have smooth := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have [F df] := (@norm_class_firstP R E V N NV GN GV A psi).1 smooth.
have [L [lp bound]] := aer_inward_compact_derivative GV cq qa df.
exists L; split=> // y ty.
rewrite -img in ty.
have [x dx <-] := ty.
have qx := @dq x dx.
have step z (qz : Q z) : exists M : H,
    has_norm_differential N NV A psi z M /\ forall v, NV (M v) <= L*N v.
  exists (F z); split; last exact (bound _ qz).
  exact (norm_class_one_differential df (@qa _ qz)).
have le := @norm_differential_convex_bound R E V N NV GN GV A Q psi L
  convex (ltW lp) step x 0 qx (@dq _ zero).
rewrite subr0 in le.
by rewrite (norm_coordinate_cancel chart (@qa _ qx)).
Qed.

Variable M : E -> H.
Hypotheses (dm : forall x, A x -> has_norm_differential N NV A psi x (M x))
  (gauss : forall x, A x -> forall v, B (M x x) (M x v) = B0 x v).
Local Notation g := (fun y => M (phi y) (phi y)).
Local Notation u := (fun y => (rho y)^-1 *: g y).

(** Source for [aer_inward_geodesic_laws]: blueprint
    eq:in:horizontalidentity and eq:in:radialfield. All the
    identities hold for the nearest point of the smaller patch. *)
Theorem aer_inward_geodesic_laws (U : set Y) (k : R)
    (tube : @aer_nearest_tube R n m T U k) :
  [ /\ @aer_base_distance R n U m T W0 s rho u,
    @aer_inward_normal R m n D psi rho &
    forall y, T y -> rho y *: u y = g y ].
Proof.
have [_ _ tw ch] := aer_inward_geodesic_patch chart od dq qa img.
have [C [_ [_ _ dc _]]] := aer_chart_derivatives ch.
have dm0 x (dx : D x) : has_norm_differential N NV D psi x (M x).
  have interior := (norm_class_continuous (norm_coordinate_class_backward ch) dx).1.
  exact (norm_differential_restrict (subset_trans dq qa) interior
    (@dm x (@qa _ (@dq _ dx)))).
have pair x (dx : D x) := @gauss x (@qa _ (@dq _ dx)).
split.
- exact (@aer_inward_geodesic_distance R m n T W0 D phi psi ch C M dc dm0 pair
    U k tube (aer_tube_manifold tube) tw).
- exact (@aer_inward_geodesic_chart R m n T W0 D phi psi ch M dm0 pair).
move=> y ty.
exact (@aer_inward_geodesic_vector R m n T W0 D phi psi ch M pair y (tw _ ty)).1.
Qed.

(** Source for [aer_inward_geodesic_regularity]: blueprint ce:center.
    The change of domain preserves the order chosen before
    Theorem 3.1. *)
Lemma aer_inward_geodesic_regularity j :
  @is_euclidean_submanifold R n m j S ->
  norm_class GN GV A psi j ->
  @is_euclidean_submanifold R n m j T /\ norm_class GN GV D psi j.
Proof.
move=> surf reg.
have [ow same _ _] := aer_inward_geodesic_patch chart od dq qa img.
split; first by rewrite same; exact (aer_open_submanifold surf ow).
apply: (norm_class_open_restriction (subset_trans dq qa) _ reg)=> x dx.
exact ((norm_domain_interior_neighbourhood GN D x).2 ((inner_norm_openP hA D).1 od x dx)).
Qed.
End InwardDistanceBounds.
