(** OpenAI (2026), Lemma 8.1. Choice of the common neighbourhood for the normal frames. *)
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
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  BaseDistance InwardChartRadius InwardTangent InwardAffine InwardOpenChart
  InwardSignedCentre InwardHigher.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP InnerNormedTopology
  EuclideanClosedSupportTubeNorm.
From Federer Require Import TensorUP Bilinear RealNormUP NormRegularityOperations
  NormDifferentialLocal NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws
  InnerNormInequalities NormOperatorNormUP ContinuousOperatorUP
  EuclideanRectangularAdjoint NormalConeUP.
From OpenAI2026aer Require Import InwardGaugeLipschitz InwardGaugeExponential
  InwardGaugeSkew InwardGaugeRotation InwardGaugeConnection InwardCellCharts.
From Federer Require Import NormMetric NormRegularityLocal InnerNormTopologyAdapters
  NormClassOneRestriction NormClassOneActualField NormBoundedLinearTopology.
From OpenAI2026aer Require Import InwardGaugeEstimate InwardGaugeUniform InwardCartan.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeChart.
Variables (R : realType) (n m j : nat).
Local Notation c := (n-m)%N.
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R c).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R c).
Local Notation B := (@euclidean_inner_product R n).
Local Notation BZ := (@euclidean_inner_product R c).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation H := (Hom Z Z).
Local Notation ZV := (Hom Z V).
Local Notation O := (@euclidean_operator_norm R c c).
Local Notation G := (@euclidean_operator_norm_is_norm R c c).
Local Notation oz := (@euclidean_operator_norm R c n).
Local Notation gz := (@euclidean_operator_norm_is_norm R c n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c n)).
Local Notation opp := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c c)).
Local Notation adj := (@euclidean_rectangular_adjoint R c n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id Z)).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (inner_metric_space hA).
Local Notation Nor S y := (inner_normal_cone N B S y).
Variables (S W : set X) (A : set Y) (phi : V -> T) (psi : T -> V).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (zero : A 0).
Local Notation frames Q k := (@aer_inward_shifted_frames R n m S Q psi j k).


(** Source for [aer_inward_gauge_chart]: blueprint eq:in:bulksigned
    and lt:new-chart-frame. Use an ambient Cartan frame on a
    neighbourhood of the original centre. The rotation is chosen
    separately in each of the shifted charts. *)
Theorem aer_inward_gauge_chart :
  (4 <= j)%N -> @is_euclidean_submanifold R n m j S ->
  norm_class GT GN A psi j ->
  exists (Q : set Y) r, [ /\ compact Q, Q `<=` A, 0 < r,
    (forall x, NT x < r -> Q x) & exists L, forall k, L <= k -> frames Q k ].
Proof.
case: j=> [|i] // jp surface reg.
have rangeS x (ax : A x) := (norm_coordinate_backward_membership chart ax).1.
have [U [F [origin smooth span orth]]] := @aer_inward_cartan R n m i S (psi 0)
  surface (rangeS _ zero).
pose D := [set x : T | A x /\ U (psi x)].
have two : (2 <= i.+1)%N := leq_trans (erefl true : (2 <= 4)%N) jp.
have lower : (2 <= i.+1-2)%N by rewrite -(leq_add2r 2) (subnK two).
have order : (i.+1-2 <= i)%N by rewrite subSS; exact: leq_subr.
have class0 := norm_class_composition (norm_class_lower (leqnSn i) reg) smooth.
have field := norm_class_lower order class0.
have dz : D 0 := conj zero origin.
have normal x (dx : D x) := span _ dx.2 (rangeS _ dx.1).
have iso x (dx : D x) := orth _ dx.2.
have [d [K [dp [kp [into family]]]]] :=
  @aer_inward_gauge_uniform R n m i.+1 D S psi (fun x => F (psi x)) lower dz field normal iso.
pose Q := @metric_closed_ball R Y 0 (d/2).
have small x (qx : Q x) : NT x < d.
  move: qx; rewrite /Q /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN; lra.
exists Q,(d/2); split.
- exact (@euclidean_closed_metric_ball_compact R m 0 (d/2)).
- move=> x qx; exact (into x (small _ qx)).1.
- lra.
- by move=> x nx; rewrite /Q /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN;
    exact (ltW nx).
by exists K; exact (family Q small).
Qed.
End InwardGaugeChart.
