(** OpenAI (2026), Lemma 7.2. Uniform constants in the configuration estimates. *)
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
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Federer Require Import EuclideanBallVolume RealExponentialLaws
  NormOperatorNormUP ContinuousOperatorUP InnerNormInequalities MeasureRestriction
  EuclideanRectangularAdjoint NormDifferentialLocal.
From OpenAI2026aer Require Import
  ChartCoordinates SelectionLaws FixedChartConfiguration DilationRoom
  BaseDilation DilationMetric GaussianCoordinates GaussianBalance HorizontalScaling
  ContactBad ContactMassOrder ContactCellLaw ContactCellInterior ContactSmallTest
  ContactSmallThreshold ContactSmallScaled ContactInteriorUniform ContactMetric
  TotalVariation MassVariation InwardSelection
  SeparationPhysical SeparationPlan SeparationPlanApplication SeparationGeometry
  SeparationRooms SeparationChartLists SeparationBottomRule SeparationPatchScale
  SeparationScalarSupply SeparationAllowance SeparationDepth SeparationEnvelope
  SeparationTransportRule SeparationChartScales SeparationSchedule
  SeparationCoordinateTransport SeparationIsomorphism SeparationDilation.

From OpenAI2026aer Require Import SeparationAtChart SeparationNumerical
  SeparationInduction SeparationAccuracy ScaledVariation
  ExcessConfigurationLaw ExcessConfigurationFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitRules.
Variables (R : realType) (n m q : nat) (qp : (0 < q)%N) (k : R).
Local Notation rules := (@aer_excess_configuration_rules R n m q qp k).
Local Notation d0 := (n-m)%N.
Local Notation vol := (@euclidean_unit_ball_volume R m).

(** Source for [aer_failure_split_rules]: blueprint ce:failed
    and lt:config. A majority fraction of three quarters
    leaves room to discard the fibres with a large tilt. *)
Theorem aer_failure_split_rules :
    (0 < m <= n)%N -> 0 <= k ->
    exists A0 B0 t0 C1 tc d1 Cp Cb, [ /\ 0 < C1, 0 < d1 &
      rules A0 B0 t0 C1 tc (1/4) d1 Cp Cb ].
Proof.
move=> md kn.
have [A0 [a2 metric]] := @aer_contact_base_metric R m n.
have ap := lt_le_trans (ltr0n R 2) a2.
have [B0 [t0 [bn tp patch]]] := @aer_patch_count_constants R n m k A0 A0 md kn ap ap.
have [Cp [Cb choose]] := aer_lemma_2_7_chart d0 qp md kn ap ap
  (mulr_ge0 (ler0n R 2) kn) (divr_gt0 (ltr01 : (0:R) < 1) (ltr0n R 128)) (ler0n R 100).
have dp : (0:R) < 1/4 by rewrite divr_gt0 ?ltr0n.
have [C1 [tc [c1 tcp cfg]]] := choose _ dp.
pose loss := 2^+m*(1+2^+m* k^+2)+A0*(8* B0).
have [d1 [low scale]] := @aer_separation_accuracy R (A0^-1*vol) loss t0 tc q m tp tcp.
exists A0,B0,t0,C1,tc,d1,Cp,Cb; split=> //.
constructor=> // e /andP[en ed].
exact (scale _ en ed).
Qed.
End FailureSplitRules.
