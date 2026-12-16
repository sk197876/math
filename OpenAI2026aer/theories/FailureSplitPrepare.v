(** OpenAI (2026), Lemma 7.2. Uniform parameters before fixing the graph. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior.
From OpenAI2026aer Require Import FailureChartFacts FailureWindowFit FailureGraphControl
  FailurePairs TiltBlock ShapeTrace.
From Federer Require Import TensorUP Bilinear LipschitzUP.
From Federer Require Import EuclideanBallVolume.
From OpenAI2026aer Require Import FailureSplitBounds FailureSplitBump FailureSplitRules
  FailureSplitPrices FailureSplitControl ExcessConfigurationFrame FluxMomentScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitPrepare.
Variables (R : realType) (m l Q e h0 : nat).
Local Notation n := (m+l)%N.
Variable qp : (0 < Q)%N.
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm IP).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (C0 k A v : R).
Local Notation low a := (a^-1*omega).
Local Notation top a := (a*omega).
Local Notation density a := (1+Q%:R*top a).
Local Notation test h := (@aer_fit_test R m h).
Local Notation control := (@aer_failure_split_control R m Q A C0 v).
Local Notation rules := (@aer_excess_configuration_rules R n m Q qp k).

(** Source for [aer_failure_split_prepare]: blueprint ce:failed
    and eq:ce:charge. Fix the constants of the configuration
    theorem and the covering estimate first, then the
    diameter, the radius, the test and the outer scale.
    None depends on the fitted function. *)
Theorem aer_failure_split_prepare :
    (0 < m)%N -> 0 < C0 -> 0 <= k -> 0 < A -> 0 < v ->
    exists u A1 B1 t1 C1 tc d1 Cp Cb D0 p1 gamma delta price,
      [ /\ 0 < u <= 1, 0 < gamma/12,
        0 < low A1*(4*delta)^+m/2/2^+m/(2*64^+m),
        [ /\ rules A1 B1 t1 C1 tc (1/4) d1 Cp Cb,
          control D0, 0 < A1, 2 < p1 & m%:R*(1/2-1/p1) < 1 ] &
        (forall z : T, NT z <= 68 ->
          exists g : T -> R, [ /\ test h0 (fun x => price^-1*g x),
            (forall x, 0 <= g x <= 1),
            (forall x, NT (x-z) <= delta -> g x = 1) &
            forall x, 2*delta <= NT (x-z) -> g x = 0 ]) /\
        forall ell b, 0 < ell <= u -> 0 < b <= u -> ell^+e <= b*ell ->
          @aer_failure_split_bounds R m l Q C0 k C1 (Cp p1) D0 v
            (low A1) (top A1) d1 price gamma delta ell b e ].
Proof.
move=> mp cp kn ap vp.
destruct (@aer_failure_split_rules R n m Q qp k
  (introT andP (conj mp (leq_addr l m))) kn)
  as [A1 [B1 [t1 [C1 [tc [d1 [Cp [Cb [c1 dp rule]]]]]]]]].
have a1 := lt_le_trans (ltr0n R 2) (aer_excess_rules_lower rule).
have av : 0 < low A1 by rewrite mulr_gt0 ?invr_gt0 //; exact (euclidean_unit_ball_volumeE R m).2.
have [D0 [positive cover]] := @aer_failure_split_control_make R m Q A C0 v ap cp vp.
have [p1 [/andP[pp _] valid]] := @aer_flux_moment_range R m.
have [gamma [gp diam]] := @aer_failure_split_diameter R m C0 v (density A1) vp.
have [delta [radius grid first second]] := @aer_failure_split_radius R C1 (Cp p1) D0
  gamma (andP gp).1.
have [price [bp bump]] := @aer_failure_split_test R m h0 delta radius.
have [u start] := @aer_failure_split_scale_make R m l C0 k D0 v (low A1) d1
  delta price (andP radius).1 dp vp av.
have s1 := aer_failure_split_unit start.
exists u,A1,B1,t1,C1,tc,d1,Cp,Cb,D0,p1,gamma,delta,price; split; first exact s1.
- exact (divr_gt0 (andP gp).1 (ltr0n R 12)).
- have p2 := ltr0n R 2.
  exact (divr_gt0 (divr_gt0 (divr_gt0
    (mulr_gt0 av (exprn_gt0 m (mulr_gt0 (ltr0n R 4) (andP radius).1))) p2)
    (exprn_gt0 m p2)) (mulr_gt0 p2 (exprn_gt0 m (ltr0n R 64)))).
- split; [exact rule|exact cover|exact a1|exact pp|exact valid].
split; first exact bump.
move=> ell b ep b0 size0.
exact (@aer_failure_split_bounds_make R m l Q C0 k C1 (Cp p1) D0 v
  (low A1) (top A1) d1 price gamma delta ell b e u cp kn positive vp av gp
  radius bp diam grid first second start ep b0 size0).
Qed.
End FailureSplitPrepare.
