(** OpenAI (2026), Theorem 3.1. An open restriction of the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness RealNormUP NormMetric TangentConeUP EuclideanSubmanifoldUP
  NormCoordinateSystemUP NormRegularity NormClassOneUP NormDifferentialUP FiniteCoordinates
  InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm EuclideanDistributionMeasureContext
  EuclideanHomOperator EuclideanLinearJacobian HomInner NormRegularityOperations
  ContinuousOperatorUP EuclideanLebesgueDimensions HomInnerCoordinates
  HausdorffMeasure HausdorffClosedCoverAgreement BorelFamilyBasic
  PartialFunctionUP PartialFunctionBasic MetricSubsetBackground RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureScaleIntegral
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement AllardLocalFirstVariation AllardBesicovitchMeasures
  AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ChartCoordinates ChartIntegral CoordinateGradient
  ContainedWeight ChartConstancy ChartPatch.
From Federer Require Import NormOpenPreimage CompactLipschitzImageOrientation
  MeasureRectifiableSubset RectifiableSetUP EuclideanHausdorffLebesgue
  ClassOneDomainNullImage MetricDensities CurrentTangentDensityScale
  MeasureSupportLaws MeasureSupportUP.
From Allard Require Import AllardRectifiableVarifolds AllardRectifiableDensity AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardSetVarifold.
From OpenAI2026aer Require Import ContainedMinimality.
From Federer Require Import CriticalManifoldClassLaws SubmanifoldStraighteningLocalAgreement
  FiniteInnerSmoothSubmanifoldUP SubmanifoldStraighteningCoordinates NormBoundedLinearTopology
  NormOpenDomainLaws NormConvexConnected InnerConvex
  NormLinearDomainLaws NormClassZeroTopology SubmanifoldChartsUP MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP.
From OpenAI2026aer Require Import RegularityStatement Minimality.
From OpenAI2026aer Require Import PatchMultiplicity.

From OpenAI2026aer Require Import ChartRestriction ContactInteriorRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedOpenChart.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (inner_metric_space hA).
Local Notation N := (inner_norm hB).
Local Notation G := (inner_norm_real_norm hB).
Local Notation M := (inner_norm hA).
Local Notation D := (inner_norm_real_norm hA).
Local Notation NX := (real_norm_metric_space G).
Local Notation NY := (real_norm_metric_space D).


Variables (A K : set Y) (p k : R).
Local Notation ball := (@metric_open_ball R Y 0 (8* p)).
Local Notation cap := (@metric_closed_ball R Y 0 (4* p)).

(** Source for [aer_signed_chart_cut]: blueprint eq:st:gamma.
    The whole compact part of radius four is retained. *)
Lemma aer_signed_chart_cut :
    open A -> is_inner_convex A -> K `<=` A -> K `<=` cap ->
    0 < p -> 0 <= k -> k*(8* p) <= 1/6 ->
    exists Z : set Y, [ /\ open Z, is_inner_convex Z, Z `<=` A, K `<=` Z &
      forall z, Z z -> k* M z <= 1/6 ].
Proof.
move=> oa convex ka outer pp kn small.
have eqn : ball = [set z : F | M (z-0) < 8* p].
  by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have cb : is_inner_convex ball.
  by rewrite eqn; exact (@norm_open_ball_convex R F M D 0 (8* p)).
exists (A `&` ball); split.
- exact (openI oa (@metric_open_ball_open R Y 0 (8* p))).
- move=> x y [ax bx] [ay by0] t tn t1.
  exact (conj (convex x y ax ay t tn t1) (cb x y bx by0 t tn t1)).
- exact: subIsetl.
- move=> z hz; split; first exact (ka _ hz).
  apply: (le_lt_trans (outer _ hz)); by rewrite ltr_pM2r // ltr_nat.
move=> z [_ bz]; rewrite eqn /= subr0 in bz.
exact (le_trans (ler_wpM2l kn (ltW bz)) small).
Qed.
End SignedOpenChart.
