(** OpenAI (2026), Corollary 2.8. Gaussian weights and
    polynomial dilations. See blueprint lt:weightedballs. *)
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
  ScalarSelection ListMatching ConfigurationConstants ConfigurationChart HeightCoordinates
  ScalarMass ConfigurationVolume ConfigurationFrame ConfigurationFibre.

From Federer Require Import MeasureSupport MeasureBinaryAddition CoveringFamilyUP.
From OpenAI2026aer Require Import ConfigurationMajority ConfigurationSupport PhysicalOrder
  ScalarPropagation NormalList DescentPatch DescentGeometry SelectionChart SelectionLaws SelectionBounds SelectionInterior CountThreshold SelectionThreshold.

From Federer Require Import FiniteNormEquivalence NormClassZeroTopology BorelContinuousRegion.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import SelectionStep BorelJacobian
  SelectionMeasure SelectionRoot SelectionRefined ConfigurationPowers
  SelectionInteger ConfigurationEstimates LocalConfiguration
  BaseDilation DilationBall DilationJacobian DilationMetric DilationChart DilationRoom DilationFamily
  DescentEstimates DescentTail DescentScale DescentBranch
  DescentExponent DescentRoot ConfigurationRefinement.
From Federer Require Import RealPower.

From OpenAI2026aer Require Import ListMomentComparison DilationRoot DilationWidth
  DilationLists ListContinuity IntegralCauchy FixedChartConfiguration
  DilationTransport DilationMass DilationSelection DilationOverlap DilationBranch.
From Federer Require Import MetricClosedBalls.

From OpenAI2026aer Require Import GaussianKernel GaussianGrowth PolynomialMoment
  PolynomialDilations ProjectedBorel CoordinateBorel GaussianMoments
  GaussianMomentBound GaussianPointwise GaussianAnnulus GaussianSupport GaussianMass WeightedConfiguration.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianWeights.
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
Variables (k A0 L0 : R).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation coef := ((3+cc)*((m%:R+1)*factor)).
Local Notation outer := [set x : Y | NT x < 4].
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation R0 s := ((s^+m)^-1).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation ball := [set x : Y | NT x < 1].
Local Notation shape := (@aer_chart_maps R n m).
Variables (j q : nat) (C0 h0 G0 : R) (qp : (0 < q)%N).
Local Notation ob := (@metric_open_ball R Y).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation low := (A0^-1*omega).
Local Notation upper := (A0*omega).

(** Source for [aer_weighted_dilations]: blueprint
    eq:lt:polynomial-dilation. Use a single list for
    the ordinary and Gaussian estimates on the whole range. *)
Definition aer_weighted_dilations (delta C1 t1 : R) (Cp Cb : R -> R) :=
  forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (curved : bool)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (W1 : set X) (Z0 : E -> Hom E (R_n R j))
    (DZ : E -> Hom E (Hom E (R_n R j)))
    (W : set X) (A : set Y) (phi : E -> T) (psi : Y -> X)
    (C : E -> Hom E T) (M0 : T -> Hom T E) (a : Y)
    (L D0 J0 t0 s d : R),
  let patch := (fun z => psi @` (ob a z)) in
  let ready := aer_dilation_input A0 L0 tube Xi D curved V P W1 Z0 DZ
    C0 q psi a W A phi C M0 h0 G0 L in
  let err := aer_dilation_error D0 J0 d in
  let width := aer_dilation_width D0 J0 d s C1 in
  let cfg := (fun t u => aer_majority_configuration V (point S) P
    (aer_height_coordinates S Z0) Ha (patch (t*s)) u (width t) delta) in
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  norm_class GT GO A M0 1%N ->
  (forall y, W y -> has_norm_differential N NT W phi y (C y)) ->
  (forall x, A x -> has_norm_differential NT N A psi x (M0 x)) ->
  open W -> 0 <= L -> 4*L*h0 <= 1 ->
  0 <= D0 -> 0 <= J0 -> 0 <= d -> 0 < s -> 1 <= t0 ->
  (forall t, 1 <= t <= t0 -> err t <= t1 /\ ready (t*s) (err t)) ->
  exists u : listQ, [ /\ cfg 1 u,
    (forall t, 1 <= t <= t0 ->
    [ /\ (exists v : listQ, cfg t v /\ aer_matches u v (4*width t)),
      aer_configuration_moments S V Z0 qp psi a (err t) (t*s) u Cp &
      aer_configuration_sup S V Z0 qp psi a (err t) (t*s) u Cb ]) &
    aer_weighted_configuration S V Z0 qp psi a phi D0 J0 d s t0 Cp Cb u ].

(** Source for [aer_weighted_dilations_intro]: blueprint
    eq:lt:polynomial-dilation. The data on the last dilation
    give a compact patch containing the domain of integration. *)
Lemma aer_weighted_dilations_intro (delta C1 t1 : R) (Cp Cb : R -> R) :
  aer_polynomial_dilations n m k A0 L0 j C0 h0 G0 qp delta C1 t1 Cp Cb ->
  aer_weighted_dilations delta C1 t1 Cp Cb.
Proof.
move=> law S U tube Xi D curved V P W1 Z0 DZ W A phi psi C M0 a L D0 J0 t0 s d
  patch ready err width cfg geo chart cm dc dm ow ln lh Dn jn dn sp one all0.
have result := @law S U tube Xi D curved V P W1 Z0 DZ W A phi psi C M0 a
  L D0 J0 t0 s d geo chart cm dc dm ow ln lh Dn jn dn sp one all0.
destruct result as [u [root bounds]].
exists u; split=> //.
have [_ [qa _]] := all0 t0 (ltac:(by rewrite one lexx)).
apply: (aer_weighted_configuration_intro tube geo chart qa Dn jn dn sp one).
- by move=> t ht; have [_ local _] := bounds t ht.
by move=> t ht; have [_ _ high] := bounds t ht.
Qed.

(** Source for [aer_corollary_2_8]: OpenAI (2026), Corollary 2.8,
    blueprint eq:lt:weighted-scalar and eq:lt:polynomial-dilation.
    Each conclusion has its own smallness hypothesis. The
    Gaussian integrals are restricted to the admissible region. *)
Theorem aer_corollary_2_8 :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 ->
  (exists t0 C : R, [ /\ 0 < t0, 0 < C & aer_gaussian_mass_law n m k A0 L0 q t0 C ]) /\
  (0 <= C0 -> 0 < h0 -> 0 <= G0 ->
    exists (delta C1 t1 : R) (Cp Cb : R -> R), [ /\
      0 < delta, upper*(1+2^+m)*delta < low, 0 < C1, 0 < t1 &
      aer_weighted_dilations delta C1 t1 Cp Cb ]).
Proof.
move=> md kn ap lp.
split; first exact (aer_corollary_2_8_mass q md kn ap lp).
move=> cn hp gn.
have result := aer_corollary_2_8_dilations j qp md kn ap lp cn hp gn.
destruct result as [delta [C1 [t1 [Cp [Cb [dp small cp tp law]]]]]].
exists delta,C1,t1,Cp,Cb; split=> //.
exact (aer_weighted_dilations_intro law).
Qed.
End GaussianWeights.
