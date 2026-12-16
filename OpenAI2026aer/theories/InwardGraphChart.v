(** OpenAI (2026), Proposition 7.4. A geodesic chart uniform over smaller graph patches *)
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
From Federer Require Import NormClassZeroTopology NormMetric
  EuclideanSubmanifoldUP MetricSubsetBackground.
From OpenAI2026aer Require Import InwardChartLipschitz InwardDistancePatch.
From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InwardGraphDomain InwardGeodesicChart InwardChartComposition.
From Federer Require Import CoveringFamilyUP InnerConvex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGraphChart.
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


Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V) (j : nat) (L : H).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi j.+2)
  (zero : A 0) (high : @is_euclidean_submanifold R n m j.+2 S)
  (jp : (2 <= j)%N) (origin : has_norm_differential N NV A psi 0 L)
  (iso : forall x, NV (L x) = N x).
Local Notation ob r := (@metric_open_ball R X 0 r).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Local Notation patch r := (psi @` ob r).
Local Notation forward D g := (@is_metric_lipschitz_bound R X Y D g 2).
Local Notation backward T h := (@is_metric_lipschitz_bound R Y X T h 2).


(** Source for [aer_inward_graph_coordinates]: blueprint ce:weights.
    Choose the compact convex neighbourhood in the geodesic
    coordinates first, then reduce the original graph radius.
    Both parametrisations and both inverses have Lipschitz
    constant at most two on the smaller patches. *)
Theorem aer_inward_graph_coordinates :
  exists (b : R) (W0 : set Y) (A0 Q : set X) (h : V -> E) (g : E -> V),
    [ /\ 0 < b, cb b `<=` A,
      [ /\ W0 `<=` W, g 0 = psi 0,
        is_norm_coordinate_system GV GN S W0 A0 h g j,
        has_norm_differential N NV A0 g 0 L &
        forall x (P : H), A0 x -> has_norm_differential N NV A0 g x P ->
          forall w, B (P x) (P w) = B0 x w ],
      [ /\ compact Q, is_inner_convex Q, Q `<=` A0, forward Q g &
        backward (g @` Q) h ] &
      forall r : R, 0 < r <= b -> exists D : set X,
        [ /\ open D, D 0, D `<=` Q, g @` D = patch r &
          [ /\ forward (ob r) psi, backward (patch r) phi &
            backward (patch r) h ] ] ].
Proof.
have [a [W0 [h [g [P [ap sub base ch [p0 dp gauss]]]]]]] :=
  @aer_inward_geodesic_chart R m n S W A phi psi j chart zero high L jp origin iso.
pose A0 := [set x : E | N x < a].
have old := @aer_inward_coordinate_order R m n S W A phi psi j.+2 chart 2
  (leq0n j).
have new := @aer_inward_coordinate_order R m n S W0 A0 h g j ch 2 jp.
have at0 : A0 0 by rewrite /A0 /= (real_seminorm_zero GN.1).
have d0 := dp _ at0; rewrite p0 in d0.
have [c [cp ca fg bg]] := @aer_inward_chart_lipschitz R m n A0 g L
  (norm_class_lower (leqnSn 1) (norm_coordinate_class_backward new)) at0 d0 iso S W0 h new.
have [d [pd da fp bp]] := @aer_inward_chart_lipschitz R m n A psi L
  (norm_class_lower (leqnSn 1) (norm_coordinate_class_backward old)) zero origin iso S W phi old.
have [e [ep [ea small]]] := @aer_inward_graph_patch R m n S W W0 A A0 phi h psi g
  old new zero at0 base c cp.
pose b := Num.min d e.
have pb : 0 < b by rewrite /b lt_min pd ep.
have bd : b <= d by rewrite /b ge_min lexx.
have be : b <= e by rewrite /b ge_min lexx orbT.
have incl : cb b `<=` A by move=> x hx; exact (da _ (le_trans hx bd)).
exists b,W0,A0,(cb c),h,g; split=> //.
- split=> // x Q ax dq w.
  by rewrite (norm_differential_unique GN GV dq (dp _ ax)) (gauss _ ax).
- split=> //.
  + exact (@euclidean_closed_metric_ball_compact R m 0 c).
  exact (@inner_metric_closed_ball_convex R E B0 hA 0 c).
move=> r /andP[rp rb].
have [od hit dq img] := small r (introT andP (conj rp (le_trans rb be))).
have into : ob r `<=` cb d by move=> x hx; exact (le_trans (ltW hx) (le_trans rb bd)).
have into1 : patch r `<=` (psi @` cb d).
  by move=> _ [x hx <-]; exists x=> //; exact (into _ hx).
have into2 : patch r `<=` (g @` cb c).
  by rewrite -img; move=> _ [x hx <-]; exists x=> //; exact (dq _ hx).
eexists; split; first exact od.
- exact hit.
- exact dq.
- exact img.
split.
- split; first exact fp.1.
  by move=> x y hx hy; exact (fp.2 _ _ (into _ hx) (into _ hy)).
- split; first exact bp.1.
  by move=> x y hx hy; exact (bp.2 _ _ (into1 _ hx) (into1 _ hy)).
split; first exact bg.1.
by move=> x y hx hy; exact (bg.2 _ _ (into2 _ hx) (into2 _ hy)).
Qed.
End InwardGraphChart.
