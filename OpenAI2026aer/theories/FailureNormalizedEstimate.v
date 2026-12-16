(** OpenAI (2026), Lemma 7.2. Uniform separation at the normalised scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume MeasureBasic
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
  ProjectionMass ReferenceWeight TubeTilt SelectionChart BaseDistance InwardChartRadius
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior ContactMetric DilationMetric DilationChart SelectionLaws FailureBaseMetric FailureChartCell FailureBaseSelection PatchVariation SelectionChart FailureCountIdentify FailureCountChoice FailureCountGrowth FailureBaseCount FailureWindowFit FailureGraphControl SelectionMeasure FailureChargeBound FailureCountDefect TotalVariation FailureCountControl FailureChargeConstants InwardCutCost InwardCutoffProfile FailureHeightMass FailureTotalMass FailureCutRates FailureNormalized FailureChartPreparation FailureRatePlan FailureRateAtFit FailureSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureNormalizedEstimate.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variable Q : nat.
Variable frame : mk2_8_2_projections T p q.

Local Notation normed := (@aer_failure_normalized R m l T p q Q frame).
Local Notation interior := (@aer_contact_signed_interior R n m true 4 Q).

(** Source for [aer_failure_normalized_estimate]: blueprint ce:failed,
    eq:ce:physicalparameters and eq:ce:charge. First choose the
    curvature bound of the reference graph. Then choose the
    exponent in the signed estimate and the lower bound for
    the height. Only the last step fixes the fitting scale. *)
Theorem aer_failure_normalized_estimate d j0 h0 C0 :
    (0 < m)%N -> (0 < l)%N -> (0 < Q)%N ->
    (6 <= d)%N -> (d+4 < j0)%N -> 0 < C0 ->
    (forall k kappa, 0 < k -> 0 < kappa ->
      exists C t0, [ /\ 1 <= C, 1 < t0 & interior k kappa C t0 ]) ->
    exists u b0 h, [ /\ 0 < u, 0 < b0, 0 < h & normed d j0 h0 C0 u 1 b0 h 64 ].
Proof.
move=> mp lp qp d6 dj cp signed.
have d4 := leq_trans (isT : (4 <= 6)%N) d6.
have ord := leq_ltn_trans (leq_addr 4 d) dj.
have range := introT andP (conj d4 ord).
have jp := leq_ltn_trans (leq0n _) ord.
have [k [r [kp rp charts]]] := @aer_failure_chart_preparation R m l T p q frame C0 cp.
pose kappa := (1/(4* j0%:R) : R).
have pos : 0 < kappa by rewrite /kappa div1r invr_gt0 mulr_gt0 ?ltr0n.
have [C [t0 [c1 late sign]]] := signed k kappa (lt_le_trans ltr01 kp) pos.
have pp := lt_le_trans ltr01 c1.
have tp := lt_trans ltr01 late.
have [A [eps [a [a1 epsp ap plan]]]] := @aer_failure_rate_plan_make R m l p q
  Q j0 k C0 C t0 mp jp kp cp pp.
have [a0 [b0 [h [a0p bp hp separate]]]] := @aer_failure_split_make R m l T p q frame
  Q d j0 h0 C0 k kappa C t0 A eps mp lp qp d6 dj cp kp pos pp tp a1 epsp.
pose u := Num.min r (Num.min a a0).
have up : 0 < u by rewrite /u !lt_min (andP rp).1 ap a0p.
exists u,b0,h; split=> //.
move=> U V ou integral stationary r0 s M -> /andP[_ su] -> start ell y f es yy ft bad.
rewrite /u !le_min in su.
have /andP[sr /andP[sa sa0]] := su.
have [_ _ geom [P0 [G0 chart]]] := @charts U V Q d j0 h0 s ell y f range es sr yy start ft.
exact (@aer_failure_rate_at_fit R m l T p q frame f y ell U V P0 G0 k Q d j0 h0
  C0 C t0 A eps a a0 b0 h s mp range cp kp a1 epsp plan separate sign ou integral stationary
  es sa sa0 yy start ft geom chart bad).
Qed.
End FailureNormalizedEstimate.
