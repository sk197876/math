(** OpenAI (2026), Lemma 7.2. Constants for the propagation on a failed fitting disc. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior ContactMetric DilationMetric DilationChart SelectionLaws FailureBaseMetric FailureChartCell FailureBaseSelection PatchVariation SelectionChart FailureCountIdentify FailureCountChoice FailureCountGrowth FailureBaseCount FailureWindowFit FailureGraphControl SelectionMeasure FailureChargeBound FailureCountDefect TotalVariation FailureCountControl FailureChargeConstants InwardCutCost InwardCutoffProfile FailureHeightMass FailureTotalMass FailureCutRates FailureChargeLengths MeanHeightBound FailureRateLimits FailureRateConstants.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureRatePlan.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Variables (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (Q j0 : nat) (k C0 C t0 : R).
Local Notation delta := ((1:R)/4096).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation vol := ((Q%:R+1)* omega*2^+m).
Local Notation price := (@aer_failure_charge_price R m Q delta).
Local Notation seed := (1/(4* price)).
Local Notation bend := (aer_mean_height_coefficient m%:R k 0).
Local Notation cut M := (@aer_failure_charge_cost R m Q k M).
Local Notation coef A0 B0 M := (@aer_failure_charge_coefficient R m Q k A0 B0 M).
Local Notation count A0 B0 t M a :=
  (@aer_failure_count_choice R m Q k A0 B0 (vol*256^+m) t (cut M a) a).
Local Notation rules A0 B0 M A := (@aer_failure_rate_constants R m n Q j0 k C A
  (coef A0 B0 M (delta/256)* price) (vol* C0^+2) t0 seed).
Local Notation bound := (@aer_failure_rate_limits R m k C0 bend).

(** Source for [aer_failure_rate_plan]: blueprint ce:failed,
    eq:ce:physicalparameters. Fix the two counting tolerances
    and the constants in the differential inequalities before
    choosing the initial scale. *)
Definition aer_failure_rate_plan (A eps a : R) :=
  exists A0 B0 t w dw M v0 v1 e u u1 L,
    [ /\ 0 <= B0, aer_inward_profile w dw M,
      aer_patch_count_law n m k A0 A0 B0 t,
      (forall f y ell P0 G0, 0 < ell <= 1 -> k*(70* ell) <= 1/6 ->
        @aer_failure_chart_data R m l p q f y ell P0 G0 k ->
        exists DM DC, @aer_failure_base_metric R m l p q f y ell P0 G0 k A0 DM DC) &
      [ /\ count A0 B0 t M (1/4) v0, count A0 B0 t M (delta/256) v1,
        coef A0 B0 M (1/4)* C0^+2 <= A,
        rules A0 B0 M A eps e u u1 L & bound u u1 v0 v1 a ] ].

(** Source for [aer_failure_rate_plan_make]: blueprint ce:failed,
    eq:ce:limitsign and eq:ce:physicalparameters. The lower
    bound eps is obtained by iteration from the mean value
    estimate at a single point. *)
Theorem aer_failure_rate_plan_make :
    (0 < m)%N -> (0 < j0)%N -> 1 <= k -> 0 < C0 -> 0 < C ->
    exists A eps a, [ /\ 1 <= A, 0 < eps, 0 < a & aer_failure_rate_plan A eps a ].
Proof.
move=> mp jp kp cp cp0.
have [A0 [B0 [t [aa bn tp law make]]]] :=
  @aer_failure_base_constants R m l p q k mp (le_trans ler01 kp).
have [w [dw [M profile]]] := @aer_inward_profile_exists R.
have an := le_trans (ler0n R 2) aa.
have [first _ rr second _] := @aer_failure_charge_lengths R 1 ltr01.
have positive a := @aer_failure_charge_positive R m Q k A0 B0 M a delta an bn (andP rr).1.
have [p0 _ pp] := positive (1/4).
have [p1 _ _] := positive (delta/256).
have choose := @aer_failure_count_choose R m Q k A0 B0 (vol*256^+m) t.
have [v0 [v0p c1]] := choose _ _ an bn tp p0 first.
have [v1 [v1p c2]] := choose _ _ an bn tp p1 second.
pose A := Num.max 1 (coef A0 B0 M (1/4)* C0^+2).
have a1 : 1 <= A by rewrite /A le_max lexx.
have budget : coef A0 B0 M (1/4)* C0^+2 <= A by rewrite /A le_max lexx orbT.
have vn := mulr_ge0 (mulr_ge0 (addr_ge0 (ler0n R Q) ler01)
  (ltW (euclidean_unit_ball_volumeE R m).2)) (exprn_ge0 m (ler0n R 2)).
have vp := divr_gt0 ltr01 (mulr_gt0 (ltr0n R 4) pp).
have [eps [e [u [u1 [L [epsp up u1p rule]]]]]] := @aer_failure_rate_constants_make
  R m n Q j0 k C A (coef A0 B0 M (delta/256)* price) (vol* C0^+2) t0 seed
  kp cp0 a1 (mulr_ge0 vn (sqr_ge0 _)) jp vp.
have [a [ap limits]] := @aer_failure_rate_limits_make R m k C0 bend u u1 v0 v1
  kp cp up u1p v0p v1p.
exists A,eps,a; split=> //.
exists A0,B0,t,w,dw,M,v0,v1,e,u,u1,L; by split=> //; split.
Qed.
End FailureRatePlan.
