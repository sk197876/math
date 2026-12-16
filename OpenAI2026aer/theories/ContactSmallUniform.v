(** OpenAI (2026), proof of Proposition 4.3.
    Uniform constants for all small nodes of a fixed iteration. *)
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
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex.

From OpenAI2026aer Require Import InwardSignedCentre.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import ContactSignedCentre IntegralCauchy WeightedImage.
From OpenAI2026aer Require Import ContactSignedUniform ContactSmallThreshold
  ContactSmallTest InwardSelection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallUniform.
Variables (R : realType) (n m : nat) (curved : bool) (j q : nat).
Variables (k k1 kappa A0 L1 t0 D : R).
Local Notation centre u := (@aer_contact_signed_centre R n m curved j u k1 kappa).
Local Notation c := (@aer_inward_scalar_constant R m k A0 L1 * (1+q%:R)).
Local Notation scales t := (@aer_contact_small_scales R m q A0 L1 t0 t D (1+c)).
Local Notation K := (@aer_contact_small_loss R m (1+c)).

(** Source for [aer_contact_small_uniform]: blueprint
    eq:ct:b-choice, eq:ct:group-budget-sum and
    eq:ct:child-parameter. Fix the constants in order, first
    for the smaller multiplicities and then for the scalar
    exception and the exponential comparison. *)
Theorem aer_contact_small_uniform (C0 : R) :
    (1 < q)%N -> 0 < A0 -> 0 <= L1 -> 0 < t0 ->
    (forall p, (0 < p < q)%N -> exists C t, centre p C t) ->
    exists C t T0, [ /\ C0 <= C, 1 < T0, 0 < K,
      (forall p, (0 < p < q)%N -> centre p C t) &
      forall T, T0 <= T -> scales t T ].
Proof.
move=> qp ap ln tp each.
have [C [t [large _ signed]]] :=
  @aer_contact_signed_uniform R n m curved j k1 kappa q C0 0 each.
have [nn _] := @aer_inward_scalar_cost R m k A0 L1 ap ln q.
have cn : 0 <= 1+c := addr_ge0 ler01 (mulr_ge0 nn (addr_ge0 ler01 (ler0n R q))).
have [T0 [lo choice0]] := @aer_contact_small_threshold R m q A0 L1 t0 t D (1+c)
  qp ap ln tp cn.
exists C,t,T0; split=> //.
exact (@aer_contact_small_loss_positive R m _ cn).
Qed.
End SmallUniform.
