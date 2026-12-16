(** OpenAI (2026), Proposition 7.4. The failed-ball estimates in two charts *)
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
  FailureTent CentreData TensorDerivative.
From OpenAI2026aer Require Import InwardLocalSeparation.
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import InwardFailedTransfer.
From OpenAI2026aer Require Import TubeTilt.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGraphComparison.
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
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).

Variables (horizontal phi : X -> Y) (failures : set (Y * R)) (a0 b0 c : R) (j : nat).
Local Notation foot := (fun x : X => horizontal (p x)).
Local Notation coord := (fun x : X => phi (p x)).
Local Notation pos := (fun z : bundle U => pt (set_val z)).
Local Notation len := (fun z : bundle U => N (pos z-p (pos z))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation s := (fun y => (NT (phi y))^+2).

Variables (graph g : Y -> X) (G0 D0 Q : set Y).
Hypotheses (zero : G0 0) (at0 : D0 0) (od : open D0) (dq : D0 `<=` Q)
  (old : graph @` G0 = S) (img : g @` D0 = S) (base : g 0 = graph 0)
  (inv : forall z, G0 z -> horizontal (graph z) = z)
  (inv0 : forall z, D0 z -> phi (g z) = z)
  (lip : is_metric_lipschitz_bound G0 graph 2)
  (lip0 : is_metric_lipschitz_bound Q g 2)
  (back : is_metric_lipschitz_bound S horizontal 2)
  (back0 : is_metric_lipschitz_bound S phi 2).


(** Source for [aer_inward_graph_inverse]: blueprint ce:weights. *)
Lemma aer_inward_graph_inverse y :
  S y -> G0 (horizontal y) /\ graph (horizontal y) = y.
Proof.
rewrite -old=> -[x hx <-].
by rewrite (@inv _ hx).
Qed.

(** Source for [aer_inward_graph_change]: blueprint ce:weights.
    Compose the Lipschitz bounds for the two parametrisations
    and their inverses. *)
Lemma aer_inward_graph_change :
  (forall y z, S y -> S z -> NT (horizontal y-horizontal z) <= 4*NT (phi y-phi z)) /\
  (forall y z, S y -> S z -> NT (phi y-phi z) <= 4*NT (horizontal y-horizontal z)).
Proof.
split.
- apply: (@aer_inward_change_bound R n m S phi horizontal g Q lip0 back).
  move=> y; rewrite -img=> -[x hx <-].
  by rewrite (@inv0 _ hx); split=> //; exact (@dq _ hx).
exact (@aer_inward_change_bound R n m S horizontal phi graph G0 lip back0
  (fun _ sy => aer_inward_graph_inverse sy)).
Qed.

(** Source for [aer_inward_graph_transfer]: blueprint ce:weights.
    The displacement and the tilt are measured relative to the
    same surface in the two charts. Only the base coordinates
    of the failed-ball tests change. *)
Theorem aer_inward_graph_transfer :
  0 < a0 ->
  @aer_inward_graph_separation R n m k S U tube V horizontal failures a0 b0 c j ->
  @aer_inward_local_separation R n m U V S k s tube horizontal phi failures a0 b0 c j.
Proof.
move=> ap tests.
have [first second] := aer_inward_graph_change.
have centre : horizontal (g 0) = 0 by rewrite base (@inv _ zero).
exact (@aer_inward_failed_transfer R n m k S U tube V horizontal phi failures
  a0 b0 c j g D0 ap tests at0 od img (fun _ hz => @inv0 _ hz) centre first second).
Qed.
End InwardGraphComparison.
