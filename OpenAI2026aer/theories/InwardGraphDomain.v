(** OpenAI (2026), Proposition 7.4. A graph subdomain in the geodesic coordinates *)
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
From Federer Require Import CoveringFamilyUP InnerNormTopologyAdapters NormOpenPreimage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGraphDomain.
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


Variables (S W W0 : set Y) (A D : set X) (phi h : V -> E) (psi g : E -> V).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi 2%N)
  (new : is_norm_coordinate_system GV GN S W0 D h g 2%N)
  (origin : A 0) (zero : D 0) (base : g 0 = psi 0).
Local Notation ob r := (@metric_open_ball R X 0 r).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Local Notation patch r := (psi @` ob r).
Local Notation small r := (D `&` (g @^-1` (W `&` (phi @^-1` ob r)))).


(** Source for [aer_inward_graph_domain]: blueprint ce:weights.
    Choose a graph radius which places the whole smaller graph
    in the prescribed geodesic ball. *)
Lemma aer_inward_graph_domain a :
  0 < a -> exists b : R, [ /\ 0 < b, cb b `<=` A &
    forall x, cb b x -> W0 (psi x) /\ ob a (h (psi x)) ].
Proof.
move=> ap.
have cp := norm_coordinate_class_backward chart.
have ch := norm_coordinate_class_forward new.
have reg := norm_class_composition (norm_class_lower (leqnSn 1) cp)
  (norm_class_lower (leqnSn 1) ch).
have hit : A 0 /\ W0 (psi 0).
  split=> //; rewrite -base; exact (norm_coordinate_backward_membership new zero).2.
have [inside close] := norm_class_continuous reg hit.
have [r [rp incl]] := inside.
have [e [ep near]] := close a ap.
pose b := Num.min r e / 2.
have bp : 0 < b by rewrite /b divr_gt0 // lt_min rp ep.
have size x (hx : cb b x) : N x < r /\ N x < e.
  have le : N x <= b.
    by move: hx; rewrite /metric_closed_ball /= (metric_sym (0:X)) inner_metric_distanceE subr0.
  have lim : N x < Num.min r e by rewrite /b in le bp; lra.
  by move: lim; rewrite lt_min=> /andP.
have into x (hx : cb b x) : A x /\ W0 (psi x).
  by have := incl _ (size _ hx).1; rewrite add0r.
exists b; split=> //.
- by move=> x hx; exact (into _ hx).1.
move=> x hx; split; first exact (into _ hx).2.
rewrite /metric_open_ball /= (metric_sym (0:X)) inner_metric_distanceE.
have ax : A (0+x) /\ W0 (psi (0+x)) by rewrite add0r; exact (into _ hx).
by have := near _ ax (size _ hx).2; rewrite add0r -[psi 0]base (norm_coordinate_cancel new zero).
Qed.

(** Source for [aer_inward_graph_open]: blueprint ce:weights.
    The same graph patch may be described by a relatively open
    subset of the new parameter domain. *)
Lemma aer_inward_graph_open r : open (small r).
Proof.
have oo := (inner_norm_openP hA (ob r)).1 (@metric_open_ball_open R X 0 r).
have first := @norm_class_zero_open_preimage R V E NV N GV GN W (ob r) phi
  (norm_class_continuous (norm_coordinate_class_forward chart)) oo.
apply: (inner_norm_openP hA _).2.
exact (@norm_class_zero_open_preimage R E V N NV GN GV D _ g
  (norm_class_continuous (norm_coordinate_class_backward new)) first).
Qed.

(** Source for [aer_inward_graph_patch]: blueprint ce:weights.
    The radius may be reduced further in the original graph
    coordinates without changing either parametrisation. *)
Theorem aer_inward_graph_patch a :
  0 < a -> exists b : R, 0 < b /\ cb b `<=` A /\ forall r : R, 0 < r <= b ->
    [ /\ open (small r), small r 0, small r `<=` cb a &
      g @` small r = patch r ].
Proof.
move=> ap.
have [b [bp sub fit]] := aer_inward_graph_domain ap.
exists b; split=> //; split=> // r /andP[rp rb].
have into : ob r `<=` cb b by move=> x hx; exact (le_trans (ltW hx) rb).
have back z (hz : small r z) : patch r (g z).
  have [dz [wy oy]] := hz.
  exists (phi (g z))=> //.
  exact (norm_coordinate_base_inverse chart (norm_coordinate_backward_membership new dz).1 wy).
split; first exact (@aer_inward_graph_open r).
- split=> //; rewrite /preimage /= base; split.
  + exact (norm_coordinate_backward_membership chart origin).2.
  by rewrite /preimage /= (norm_coordinate_cancel chart origin) /metric_open_ball /= mdistxx.
- move=> z hz; have [x ox eqn] := back _ hz.
  have [_ close] := fit x (into _ ox).
  by rewrite eqn (norm_coordinate_cancel new hz.1) in close; exact (ltW close).
apply/seteqP; split; first by move=> _ [z hz <-]; exact (back _ hz).
move=> _ [x ox <-].
have [sy wy] := norm_coordinate_backward_membership chart (sub _ (into _ ox)).
have [wy0 _] := fit x (into _ ox).
have inv := norm_coordinate_base_inverse new sy wy0.
exists (h (psi x))=> //; split; first exact (norm_coordinate_forward_range new wy0).
by rewrite /preimage /= inv; split=> //; rewrite /preimage /= (norm_coordinate_cancel chart (sub _ (into _ ox))).
Qed.
End InwardGraphDomain.
