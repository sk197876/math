(** OpenAI (2026), Propositions 7.4 and 8.4. Regularity in the original coordinates of the graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import LipschitzUP HomInnerCoordinates.
From OpenAI2026aer Require Import InwardControlChart InwardCentreDomain InwardSignedCentre
  CollarInterval CentreExclusion CentreRegularity FailedBalls RegularityStatement
  FailureTent CentreData TensorDerivative InitialInfluence.
From Federer Require Import PartialFunctionUP.
From OpenAI2026aer Require Import InwardRegularity InwardLocalSeparation InwardLocalBounds
  CentreDensity CentreUniform CentreEstimates CentreScale TubeMaximum.
From Federer Require Import CriticalManifoldClassLaws.
From OpenAI2026aer Require Import InwardLocalRegularity InwardGraphComparison
  InwardFailedTransfer InwardGraphChart InwardChartComposition.
From OpenAI2026aer Require Import RegularityStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGraphRegularity.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).

Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation ob r := (@metric_open_ball R Y 0 r).
Variables (horizontal : X -> Y) (graph : Y -> X) (q : nat).
Local Notation b := (graph 0).
Local Notation patch r := (graph @` ob r).


(** Source for [aer_inward_graph_criterion]: blueprint ce:center,
    ce:weights and in:finish. These are the data to be checked
    on a small graph patch by the centre construction. The tube
    and the varifold may depend on the chosen radius. *)
Definition aer_inward_graph_criterion (r : R) :=
  let S := patch r in
  let p := point S in
  forall (k : R) (U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (V : set (bundle U) -> \bar R) (P : E -> H),
  let weight := @local_varifold_weight R n m U V in
  let dn := @aer_normal_derivative R n m S D in
  let curvature := fun y => N (aer_mean_field Xi y) + `|(dn y : HN)| in
  aer_selection_tube k S Xi D true V P -> U b ->
  partial_function_graph (metric_density m weight) b (q%:R:R)%:E ->
  (forall y, S y -> NT (horizontal y) <= N (y-b)) ->
  forall (failures : set (Y * R)) (K a0 b0 c C : R) (i : nat),
  let tent := fun x => aer_tent failures (horizontal (p x)) in
  0 < a0 -> 0 < b0 -> 0 < c -> 0 < C -> (m+4 <= i)%N ->
  aer_failure_limits failures K -> 1 < K ->
  (forall x ell, failures (x,ell) -> ell <= 1) ->
  (forall x, U x -> measure_support weight x -> N (x-p x) <= C*(tent x)^+i) ->
  (forall x, U x -> curvature (p x) <= C*(tent x)^+(2*i-4)%N) ->
  @aer_inward_graph_separation R n m k S U tube V horizontal failures a0 b0 c i ->
  @aer_regular_points R n m U V b.

Variables (S0 W : set X) (A : set Y) (j d : nat) (L : Hom T E).
Local Notation J0 := ((2+(m+d.-1))%N%:R:R).
Local Notation kappa := (1/(8*(2*J0+4))).
Hypotheses (chart : is_norm_coordinate_system GN GT S0 W A horizontal graph j.+2)
  (zero : A 0) (high : @is_euclidean_submanifold R n m j.+2 S0)
  (jp : (4 <= j)%N) (origin : has_norm_differential NT N A graph 0 L)
  (iso : forall x, N (L x) = NT x)
  (mn : (0 < m <= n)%N) (qp : (0 < q)%N) (p4 : (4 <= d)%N)
  (signed : forall k1, 0 < k1 -> exists C t1,
    @aer_inward_signed_centre R n m j q k1 kappa C t1).

(** Source for [aer_inward_graph_regularity]: blueprint ce:weights,
    in:collar and in:finish. All geodesic coordinates, changes of
    parameter, normal gauges and radial fields are constructed
    before invoking the local regularity argument. *)
Theorem aer_inward_graph_regularity :
  exists b0 : R, 0 < b0 /\ forall r, 0 < r <= b0 -> aer_inward_graph_criterion r.
Proof.
have j2 := leq_trans (isT : (2 <= 4)%N) jp.
have [e [W1 [A0 [Q [phi [psi [ep sub [ww base ch d0 gauss]
    [cq convex qa lip0 _] fit]]]]]]] :=
  @aer_inward_graph_coordinates R m n S0 W A horizontal graph j L
    chart zero high j2 origin iso.
have smooth := norm_coordinate_class_backward ch.
have new := @aer_inward_coordinate_order R m n S0 W1 A0 phi psi j ch 2 j2.
have surface := @critical_submanifold_lower_class R n m j.+2 j S0
  (leq_trans (leqnSn j) (leqnSn j.+1)) high.
exists e; split=> // r rr.
have [D0 [od at0 dq img [lip back back0]]] := fit r rr.
have small : ob r 0 by rewrite /metric_open_ball /= mdistxx; exact (andP rr).1.
have inv z (hz : ob r z) : horizontal (graph z) = z.
  exact (norm_coordinate_cancel chart (sub _ (le_trans (ltW hz) (andP rr).2))).
have inv0 z (hz : D0 z) : phi (psi z) = z :=
  norm_coordinate_cancel new (qa _ (dq _ hz)).
have old : graph @` ob r = patch r by [].
have inverse y (sy : patch r y) : ob r (horizontal y) /\ graph (horizontal y) = y.
  by move: sy=> [x hx <-]; rewrite (inv _ hx).
pose S := patch r.
rewrite /aer_inward_graph_criterion /=.
move=> k U tube Xi D V P geo ub den contraction
  failures K a0 b0 c C i ap bp cp Cp order limits k1 bound height bend tests.
pose weight := @local_varifold_weight R n m U V.
have local0 := @aer_inward_graph_transfer R n m k S U tube V horizontal phi failures
  a0 b0 c i graph psi (ob r) D0 Q small at0 od dq old img base inv inv0 lip lip0
  back back0 ap tests.
have ub0 : U (psi 0) by rewrite base.
have den0 : partial_function_graph (metric_density m weight) (psi 0) (q%:R:R)%:E
  by rewrite base.
have proj y (sy : S y) : NT (horizontal y) <= N (y-psi 0)
  by rewrite base; exact (contraction _ sy).
rewrite -[graph 0]base.
exact (@aer_inward_local_regularity R n m k S U tube Xi D V P S0 W1 A0 D0 Q phi psi
  geo new od at0 dq cq convex qa img q qp ub0 den0 d j jp surface smooth mn p4 gauss signed
  horizontal failures K 2 (ob r) graph proj lip (ltr0n R 2) inverse
  a0 b0 c C i ap bp cp Cp order limits k1 bound height bend local0).
Qed.
End InwardGraphRegularity.
