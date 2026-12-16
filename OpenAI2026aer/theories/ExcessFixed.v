(** OpenAI (2026), Section 5. The common configuration constants. *)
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
  SeparationUniform ExcessConfigurationLaw ExcessConfigurationFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessFixed.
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
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).

Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).

Local Notation vol := (@euclidean_unit_ball_volume R m).
Local Notation h0 := ((1:R)/128).
Local Notation log := (@RealExponential.logarithm R).
Local Notation d0 := (n-m)%N.
Variables (curved : bool) (j q : nat) (qp : (0 < q)%N) (k kappa : R).
Local Notation interior d := (@aer_contact_signed_interior R n m curved j d k kappa).
Local Notation deg := ((100* m.+1)%N%:R : R).
Local Notation goal := (@aer_separation_physical R n m curved j q qp k kappa deg).
Local Notation rules := (@aer_excess_configuration_rules R n m q qp k).

(** Source for [aer_excess_fixed]: blueprint eq:ex:threshold-cells
    and ex:bands. The fraction in the configuration lemma
    serves both for matching two lists and for invoking
    the separated estimate. The constants are fixed
    before choosing the coefficient of the reference cost. *)
Record aer_excess_fixed (A0 B0 t0 C1 tc delta d1 : R)
    (Cp Cb : R -> R) (C ts : R) : Prop := {
  aer_excess_fixed_rules : rules A0 B0 t0 C1 tc delta d1 Cp Cb;
  aer_excess_fixed_size : [ /\ 0 < C1, 0 < d1, 0 < delta & delta <= 1/2 ];
  aer_excess_fixed_overlap : 2*(A0*vol)*4^+m*delta < A0^-1*vol;
  aer_excess_fixed_cost : 1 <= C;
  aer_excess_fixed_time : 1 < ts;
  aer_excess_fixed_separation : (1 < q)%N -> goal (C1/16) delta C ts
}.

(** Source for [aer_excess_fixed_exists]: blueprint ex:initialization
    and eq:ex:threshold-cells. When q is one there is
    no partition into two nonempty groups. *)
Theorem aer_excess_fixed_exists :
  (0 < m <= n)%N -> (2 <= j)%N ->
  0 <= k -> 0 < kappa -> (curved = false -> k = 0) ->
  (forall d, (0 < d < q)%N -> exists c t, interior d c t) ->
  exists A0 B0 t0 C1 tc delta d1 Cp Cb C ts,
    aer_excess_fixed A0 B0 t0 C1 tc delta d1 Cp Cb C ts.
Proof.
move=> md jp kn kp flat lower.
have [A0 [a2 metric]] := @aer_contact_base_metric R m n.
have ap := lt_le_trans (ltr0n R 2) a2.
have [B0 [t0 [bn tp patch]]] := @aer_patch_count_constants R n m k A0 A0 md kn ap ap.
have [Cp [Cb choose]] := aer_lemma_2_7_chart d0 qp md kn ap ap
  (mulr_ge0 (ler0n R 2) kn) (divr_gt0 (ltr01 : (0:R) < 1) (ltr0n R 128)) (ler0n R 100).
have [d [dp hit]] := @aer_separation_fraction R m A0 ap.
have [delta [pos [dd sep]]] : exists delta : R, 0 < delta /\ delta <= d /\
    forall C1, exists C ts, [ /\ 1 <= C, 1 < ts &
      (1 < q)%N -> goal (C1/16) delta C ts ].
  case: (ltnP 1 q)=> [large|small]; last first.
    exists d; split=> //; split=> // C1; exists 1,2; split=> //.
    - by rewrite ltr1n.
  have [d2 [d2p ok]] := @aer_separation_uniform R n m curved j q qp k kappa
    md jp large kn kp flat lower.
  have pos : 0 < Num.min d d2 by rewrite lt_min dp d2p.
  exists (Num.min d d2); split=> //; split; first by rewrite ge_min lexx.
  move=> C1.
  have pp : 0 < deg by rewrite ltr0n muln_gt0.
  have le : 0 < Num.min d d2 <= d2 by rewrite pos ge_min lexx orbT.
  have [C [ts [c1 sp all]]] := ok _ _ (C1/16) le pp.
  by exists C,ts.
have [short overlap] := hit _ (introT andP (conj pos dd)).
have [C1 [tc [c1 tcp cfg]]] := choose _ pos.
have [C [ts [price start signed]]] := sep C1.
pose loss := 2^+m*(1+2^+m* k^+2)+A0*(8* B0).
have [d1 [low scale]] := @aer_separation_accuracy R (A0^-1*vol) loss t0 tc q m tp tcp.
exists A0,B0,t0,C1,tc,delta,d1,Cp,Cb,C,ts; constructor=> //.
constructor=> // e /andP[en ed].
exact (scale _ en ed).
Qed.
End ExcessFixed.
