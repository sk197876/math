(** OpenAI (2026), Lemma 7.2. Uniform choices on all the fitting disks. *)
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
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import CriticalManifoldClassLaws EuclideanSubmanifoldUP
  EuclideanRectangularAdjoint NormLinearDomainLaws InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedJet GluedMinimal GluedProper
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureWindowFit FailureWindowSize FailureChartSource FailureChartLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChartPreparation.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation bundle U := (@metric_subset R GB (pi @^-1` U)).
Local Notation patch := (@aer_failure_graph_patch R m l p q).
Local Notation chart := (@aer_failure_chart_data R m l p q).
Local Notation initial U V := (@aer_failure_bounds R m l p q U V).
Local Notation fit U V Q := (@aer_fit_patch_data R m l T p q 0 U V Q frame).

(** Source for [aer_failure_chart_preparation]: blueprint
    eq:ce:physicalparameters. First fix the chart constant
    and then the threshold for the first disk. The threshold
    is independent of the number of fitting steps. *)
Theorem aer_failure_chart_preparation C0 :
    0 < C0 ->
    exists k u, [ /\ 1 <= k, 0 < u <= 1/100 &
    forall (U : set (X n)) (V : set (bundle U) -> \bar R) Q d e h0 s ell y f,
    (4 <= d < e)%N -> 0 < ell <= s -> s <= u -> N m y <= s ->
    initial U V Q (512* s) ->
    fit U V Q (512* s) s ell (s^+d) C0 e d h0 y f ->
    let b := s^+d*(ell/s)^+e.-1 in
    [ /\ 0 < C0* b <= 1/8, @aer_failure_window_fit R m l p q f y ell U V (512* s) (C0* b),
      patch f y ell d k & exists P0 G0, chart f y ell P0 G0 k ] ].
Proof.
move=> cp.
have [r [a [k [rp ap large make]]]] := @aer_failure_chart_source R m l T p q frame.
have [u [uu limits]] := aer_failure_chart_limits rp ap large cp.
exists k,u; split=> // U V Q d e h0 s ell y f /andP[d4 de] es su yy start ft b.
have [room thin cr tiny] := limits s ell es su.
have /andP[ep es0] := es.
have /andP[up small] := uu.
have small0 := le_trans su small.
have size : 0 < ell <= 1/100 by rewrite ep (le_trans es0 small0).
have one : s <= 1 by apply: le_trans small0 _; rewrite div1r invf_le1 ?ler1n ?ltr0n.
have wide : (3 <= d < e)%N by rewrite (leq_trans (leqnSn 3) d4) de.
have [_ _ _ bound] := @aer_failure_window_size_bounds R ell d e s C0 wide es one cp tiny.
have [hf jf mf] := @aer_failure_window_size_data R m l T p q frame f y ell U V
  Q d e h0 s C0 wide es one yy cp tiny start ft.
have [geom data] := make f y ell k d (C0* s) (le_trans yy small0) size room
  (lexx _) thin d4 (ltW (mulr_gt0 cp (lt_le_trans ep es0))) cr tiny jf mf.
by split.
Qed.
End FailureChartPreparation.
