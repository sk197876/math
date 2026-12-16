(** OpenAI (2026), Lemma 2.7. Dependence of the constants
    for the majority assertion. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

From Federer Require Import PushforwardMeasurableSets.
From OpenAI2026aer Require Import WeightedImage DensityComparison.
From OpenAI2026aer Require Import ScalarError.
From Federer Require Import RealNormUP NormMetric EuclideanHomOperator
  EuclideanLinearJacobian NormCoordinateSystemUP InnerNormInequalities
  BorelRegularMeasureUP RadonMeasureUP EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import CoordinateGradient CoordinateTest CompactCoordinates
  ReferenceArea ChartPullback ChartCount ScalarArea ScalarTests ProjectedRadon ProjectedComparison.
From OpenAI2026aer Require Import ProjectedArea FibreEntries DensityEntries WeightedFormula.

From Federer Require Import EuclideanLebesgueDimensions BorelFiniteRealProduct
  SummableRealFunctionUP.
From OpenAI2026aer Require Import WeightedChart ScalarReciprocal ScaledPatch.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact MeasureIntegralUniqueness.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import LiftCurvature RealIntegrals CountGradient BundleCut
  PotentialProfile ScalarFrame ScalarField ScalarTrace ScalarCurvature ScalarMetric
  ScalarFactors WeightedDivision MultiplierBounds MultiplierLength MultiplierVariation
  GradientRow GradientData CountAction CountPotential CountUniform PotentialWeakSum
  MultiplierScale MultiplierGradient MultiplierOscillation.
From Federer Require Import MeasureScaleIntegral.
From Allard Require Import AllardSliceProfile.
From OpenAI2026aer Require Import HeightFrame HeightComposition SmoothHalfline
  FibrePositions FibreOscillation TransitionWidth ScalarVolume RankConcentration FibreMatching FibreSelection ScalarOrder.

From Federer Require Import EuclideanBallVolume RegularMeasureUP MeasureFiniteUnionBound.
From OpenAI2026aer Require Import FibreTests MajoritySelection MajorityVolume
  ScalarSelection ListMatching.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationConstants.
Variables (R : realType) (m j q : nat) (k A0 L0 M1 C0 B0 delta : R).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation err := (2*A0*B0).

(** Source for [aer_configuration_law]: blueprint lt:config,
    majority assertion. The hypothesis on the scalar count
    is the error estimate in Lemma 2.5. *)
Definition aer_configuration_law (K t : R) :=
  exists L J B T : R, [ /\ 0 < L, 0 < J, 0 <= B, aer_multiplier_law m B &
    [ /\ 0 < T, aer_smooth_halfline T &
    forall (X : choiceType) (mu : set X -> \bar R) (U V : set X)
      (a : X -> listQ) (d s v : R), is_measure mu -> is_regular_measure mu ->
      mu U = v%:E -> A0^-1*omega <= v -> 0 <= d -> d <= t ->
      (mu (U `&` ~` V) <= (err*d)%:E)%E ->
      aer_linear_tests mu V a L (aer_fibre_factor m k A0 L0 M1 B*(d+T*L*C0/J))
        (J*s*Num.sqrt d) ->
      exists x, (U `&` V) x /\
        (mu (U `&` [set y | ~ (V y /\ aer_matches (a y) (a x)
          (K*s*Num.sqrt d)%R)]) <= (delta*v)%:E)%E ] ].

(** Source for [aer_configuration_constants]: blueprint lt:config,
    second proof of finite selection. Choose the energy threshold
    and the matching constant before the varifold and the chart. *)
Theorem aer_configuration_constants :
  (0 < m)%N -> 0 <= k -> 0 < A0 -> 0 <= L0 -> 0 <= M1 -> 0 <= C0 ->
  0 <= B0 -> 0 < delta ->
  exists K t : R, [ /\ 0 < K, 0 < t & aer_configuration_law K t ].
Proof.
move=> md kn ap ln mp cn bn dp.
have [B [bp law]] := aer_multiplier_uniform R md.
have gn := @aer_fibre_factor_nonnegative R m k A0 L0 M1 B kn ap ln mp bp.
have [T [tp cut]] := aer_smooth_halfline_exists R.
have ip : 0 < A0^-1 by rewrite invr_gt0.
have wp := mulr_gt0 ip (euclidean_unit_ball_volumeE R m).2.
have en := mulr_ge0 (mulr_ge0 (ler0n R 2) (ltW ap)) bn.
have sel := aer_majority_selection j q en gn (ltW tp) cn wp dp.
destruct sel as [L [J [K [t [lp jp kp st proof]]]]].
exists K,t; split=> //.
by exists L,J,B,T; split=> //; split.
Qed.
End ConfigurationConstants.
