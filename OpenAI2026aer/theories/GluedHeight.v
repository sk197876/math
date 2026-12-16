(** OpenAI (2026), Proposition 7.3. Evaluation of the tent at the nearest point *)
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
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedHalf.
Variable R : realType.

(** Source for [aer_glued_half]: blueprint ce:center,
    eq:ce:geometry. If replacing a point by its projection
    moves it by at most half the tent, the tent can decrease
    by at most a factor two. *)
Lemma aer_glued_half (a b c d : R) :
  a-b <= c -> c <= (1/2)*a -> a <= d ->
  a <= 2*b /\ c <= d/2.
Proof. by move=> gap high le; split; lra. Qed.
End GluedHalf.

Section GluedHeight.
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

Variables (b : X) (horizontal : X -> Y) (failures : set (Y * R)) (K C : R) (j : nat).
Local Notation t := (aer_tent failures).
Local Notation h x := (t (horizontal x)).
Hypotheses (cp : 0 < C) (j2 : (2 <= j)%N)
  (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y))
  (zero : horizontal b = 0)
  (limits : aer_failure_limits failures K)
  (bound : forall x ell, failures (x,ell) -> ell <= 1).


(** Source for [aer_glued_height_small]: blueprint ce:center,
    eq:ce:geometry. At the horizontal coordinate of the point
    the height is controlled by a constant times the square of
    the tent. This suffices to move the argument of the tent to
    the nearest point. *)
Lemma aer_glued_height_small (x y : X) :
  2*C*N (x-b) <= 1 -> N (x-y) <= C*(h x)^+j ->
  [ /\ N (x-y) <= N (x-b)/2, h x <= 2*h y &
    N (x-y) <= C*2^+j*(h y)^+j ].
Proof.
move=> small high.
have [size le] := aer_tent_size limits bound (horizontal x).
have nx := lip x b; rewrite zero subr0 in nx.
have gap := le_trans (ler_norm _) (le_trans
  (aer_tent_lipschitz ler01 bound (horizontal x) (horizontal y)) (lip x y)).
have low := (andP size).1.
have lx := le_trans le nx.
have half : C*(h x) <= 1/2.
  apply: le_trans (ler_wpM2l (ltW cp) lx) _.
  by rewrite ler_pdivlMr // mulrC mulrA.
have sq := le_trans high (ler_wpM2l (ltW cp) (aer_witness_power size j2)).
rewrite expr2 mulrA in sq.
have short := le_trans sq (ler_wpM2r low half).
have [arg small0] := aer_glued_half gap short lx.
split; [exact small0 | exact arg |].
rewrite -mulrA -exprMn.
exact (le_trans high (ler_wpM2l (ltW cp) (lerXn2r j low (le_trans low arg) arg))).
Qed.

Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (psi : Y -> X) (mu : set X -> \bar R).
Local Notation p := (point S).
Hypotheses (small : forall x, U x -> 2*C*N (x-b) <= 1)
  (inside : forall x, U x -> S (psi (horizontal x)))
  (height : forall x, U x -> measure_support mu x ->
    N (x-psi (horizontal x)) <= C*(h x)^+j).

(** Source for [aer_glued_height]: blueprint ce:center,
    eq:ce:geometry. The vertical error of the graph is an upper
    bound for the distance to the graph. *)
Theorem aer_glued_height x :
  U x -> measure_support mu x ->
  [ /\ N (x-p x) <= N (x-b)/2, N (x-p x) <= C*(h x)^+j &
    N (x-p x) <= C*2^+j*(h (p x))^+j ].
Proof.
move=> ux sx.
have close := (federer1959_nearest_point_specification (aer_tube_unique tube ux)).1.
have le := le_trans (inner_nearest_minimal_law close (subset_closure (@inside x ux)))
  (@height x ux sx).
have [short _ transfer] := aer_glued_height_small (@small x ux) le.
split; [exact short|exact le|exact transfer].
Qed.
End GluedHeight.
