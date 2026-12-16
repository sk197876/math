(** OpenAI (2026), Proposition 7.4. Existence of geodesic coordinates *)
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
From OpenAI2026aer Require Import InwardChristoffel.
From Federer Require Import NormDiffeomorphismUP NormDiffeomorphismSourceRestriction
  NormOpenDomainLaws NormHigherCurveDerivativeUP.
From OpenAI2026aer Require Import InwardExponentialMap InwardChristoffelChart
  InwardChartComposition InwardRayChart InwardPathCurve.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGeodesicChart.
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

Local Notation F := (Hom E E).
Local Notation OF := (@euclidean_operator_norm R m m).
Local Notation GF := (@euclidean_operator_norm_is_norm R m m).
Local Notation Z := (@ContinuousMultilinear.space R 1%N E F N OF GN GF).
Local Notation NZ := (@ContinuousMultilinear.norm R 1%N E F N OF GN GF).
Local Notation ez := (@ContinuousMultilinear.evaluation R 1%N E F N OF GN GF).
Local Notation hz := (@ContinuousMultilinear.laws R 1%N E F N OF GN GF).
Local Notation gz := (continuous_multilinear_norm_is_norm GF hz).
Local Notation A0 := (fun z : Z => fun v : E => continuous_multilinear_one_evaluation hz z v).
Local Notation A1 := (fun L : F => fun v : E => L v).

Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V) (j : nat).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi j.+2)
  (zero : A 0) (high : @is_euclidean_submanifold R n m j.+2 S).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Q := (fun x => tau (psi x)).
Local Notation surface := (@critical_submanifold_lower_class R n m j.+2 2 S
  (leq0n j) high).

Variable L : H.
Hypotheses (jp : (2 <= j)%N) (origin : has_norm_differential N NV A psi 0 L)
  (iso : forall x, NV (L x) = N x).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation ball r := [set x : E | N x < r].
Local Notation coord i := (fun y => i (phi y)).
Local Notation map0 e := (fun x => psi (e x)).
Local Notation full := (@has_norm_differential R R^o E abs N setT).
Local Notation C := (@scalar_coefficient_linear_map R E).


(** Source for [aer_inward_exponential_metric]: blueprint ce:weights.
    Solve the geodesic equation with the Christoffel coefficients
    of the given parametrisation. The endpoint map changes the
    parameters and gives Gauss’ identity on the half-ball. *)
Lemma aer_inward_exponential_metric :
  exists (r : R) (e i : E -> E) (P : E -> H),
    [ /\ 0 < r, e 0 = 0, e @` ball r `<=` A,
      is_norm_diffeomorphism GN GN (ball r) (e @` ball r) e i j &
      [ /\ P 0 = L,
        (forall x, ball r x -> has_norm_differential N NV (ball r) (map0 e) x (P x)) &
        forall x, ball (r/2) x -> forall w, B (P x x) (P x w) = B0 x w ] ].
Proof.
have [U [M [D [h [at0 sub interior ch [dm dd coeff]]]]]] :=
  @aer_inward_christoffel_chart R m n S W A phi psi j chart zero high.
have [bb bd] := @aer_inward_christoffel_action R m.
have pos : (0 < j)%N := leq_trans (isT : (1 <= 2)%N) jp.
have [r [e [i [rp e0 i0 inv [de eu path]]]]] :=
  @aer_inward_exponential_map R m F Z OF NZ GF gz U j h A0 A1 pos at0 ch bb bd.
have old := @aer_inward_coordinate_order R m n S W A phi psi j.+2 chart j
  (leq_trans (leqnSn j) (leqnSn j.+1)).
have incl := subset_trans eu sub.
have big := @aer_inward_chart_composition R m n S W A phi psi j old
  (ball r) (e @` ball r) e i inv incl.
have small := aer_inward_coordinate_order big jp.
have hit : ball r 0 by rewrite /= (real_seminorm_zero GN.1).
have [_ dg] := @aer_inward_chart_origin R m n A psi j
  (ball r) (e @` ball r) e i inv incl L hit e0 de origin.
have df z (uz : U z) := norm_differential_restrict sub (interior _ uz) (dm _ (sub _ uz)).
have curves v (bv : ball r v) :
    exists x u a : R -> E, forall t, 0 <= t <= 1 ->
      [ /\ psi (x t) = map0 e (t *: v), U (x t), full x t (C (u t)),
        full u t (C (a t)) &
        M (x t) (a t) = - Q (x t) (D (x t) (u t) (u t)) ].
  have [x [u [_ law]]] := path _ bv.
  exists x,u,(fun t => - A1 (A0 (h (x t)) (u t)) (u t))=> t unit.
  have [xt ux dx du] := law _ unit.
  split=> //.
  - by rewrite xt.
  by rewrite -scaleN1r (linZ (hom_linear _)) scaleN1r (coeff _ ux).
have [P metric] := @aer_inward_ray_metric R m n S _ (coord i) (map0 e) r
  small surface U psi M D rp df dd curves L dg iso.
by exists r,e,i,P.
Qed.

(** Source for [aer_inward_geodesic_chart]: blueprint ce:weights.
    A chart and a submanifold of class j plus two suffice for
    a geodesic chart of class j. Its differential at the centre
    is the given isometry. The construction is local. *)
Theorem aer_inward_geodesic_chart :
  exists (a : R) (W0 : set Y) (phi0 : V -> E) (psi0 : E -> V) (P : E -> H),
    [ /\ 0 < a, W0 `<=` W, psi0 0 = psi 0,
      is_norm_coordinate_system GV GN S W0 (ball a) phi0 psi0 j &
      [ /\ P 0 = L,
        (forall x, ball a x -> has_norm_differential N NV (ball a) psi0 x (P x)) &
        forall x, ball a x -> forall w, B (P x x) (P x w) = B0 x w ] ].
Proof.
have [r [e [i [P [rp e0 into inv [p0 dp gauss]]]]]] := aer_inward_exponential_metric.
have sub : ball (r/2) `<=` ball r by move=> x; rewrite /=; lra.
have domain x (hx : ball (r/2) x) : norm_domain_interior N (ball (r/2)) x.
  have h := @norm_open_ball_domain_interior R E N GN 0 (r/2) x (ltac:(by rewrite subr0)).
  have eqn : (fun y => is_true (N (y-0) < r/2)) = ball (r/2) by apply: funext=> y; rewrite subr0.
  by rewrite eqn in h.
have old := @aer_inward_coordinate_order R m n S W A phi psi j.+2 chart j
  (leq_trans (leqnSn j) (leqnSn j.+1)).
pose D := [set z : E | (e @` ball r) z /\ ball (r/2) (i z)].
have smaller := @norm_diffeomorphism_source_restriction R E E N N GN GN
  (ball r) (ball (r/2)) (e @` ball r) e i j inv sub domain.
have inside : D `<=` A by move=> x [dx _]; exact (into x dx).
have res := @aer_inward_chart_composition R m n S W A phi psi j old
  (ball (r/2)) D e i smaller inside.
exists (r/2), (W `&` (phi @^-1` D)), (coord i), (map0 e), P.
split.
- by rewrite divr_gt0.
- exact (@subIsetl Y W (phi @^-1` D)).
- by rewrite e0.
- exact res.
split; first exact p0.
- move=> x hx.
  exact (norm_differential_restrict sub (domain _ hx) (dp _ (sub _ hx))).
exact gauss.
Qed.
End InwardGeodesicChart.
