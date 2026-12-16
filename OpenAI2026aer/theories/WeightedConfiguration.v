(** OpenAI (2026), Corollary 2.8. Both Gaussian estimates
    on a finite range of dilations in the same chart. *)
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
  GaussianMomentBound GaussianPointwise GaussianAnnulus GaussianSupport GaussianMass.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedConfiguration.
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
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (j : nat) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))) (C0 : R).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation g := (aer_height_coordinates S Z0).
Variables (q : nat) (qp : (0 < q)%N) (psi : Y -> X) (a : Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch r := (psi @` (ob a r)).
Local Notation region r := (p @^-1` (patch r)).
Local Notation supp := (U `&` measure_support weight).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation pow := (@real_power R).
Local Notation dist u x := (aer_list_distance qp u (g x)).
Local Notation sup0 := (aer_configuration_sup S V Z0 qp psi a).
Local Notation moment := (aer_configuration_moments S V Z0 qp psi a).
Variables (W : set X) (A : set Y) (phi : E -> T).
Variables (D0 J0 d s t0 : R) (Cp Cb : R -> R) (u : listQ).
Local Notation err := (aer_dilation_error D0 J0 d).
Local Notation E0 := (@RealExponential.exponential R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Zg := (pow (2*pi) (-(m%:R/2))).
Local Notation G := (aer_gaussian a s m).
Local Notation disk t := (ob a (t*s)).
Local Notation Q := (cb a (32*(t0*s))).

(** Source for [aer_weighted_configuration]: blueprint
    eq:lt:polynomial-dilation. The Gaussian integral is taken
    against the projected moment. At an individual support
    point use the Gaussian with the volume factor removed. *)
Definition aer_weighted_configuration :=
  (forall z : R, 2 < z -> m%:R*(1/2-1/z) < 1 ->
    let K1 := aer_gaussian_moment_coefficient m J0 z in
    let eta := aer_chart_moment S V Z0 qp psi Q phi u z in
    0 < K1 /\
    (measure_with_density eta (real_total_integrand G) (disk t0) <=
      (K1*pow (`|Cp z|*s*Num.sqrt (D0*d)) z)%:E)%E) /\
  (let K2 := Zg*aer_support_coefficient J0 in
    0 < K2 /\
    forall beta : R, 0 < beta -> beta < 1/2 -> m%:R*beta < 1 ->
    forall x, supp x -> region (t0*s) x ->
      s^+m * G (phi (p x)) * dist u x <=
        K2 * (`|Cb beta|*s*pow (D0*d) beta)).

(** Source for [aer_weighted_configuration_intro]: blueprint
    eq:lt:polynomial-dilation. Pass from the estimates on
    concentric balls to the Gaussian on the largest ball. *)
Theorem aer_weighted_configuration_intro :
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  Q `<=` A -> 0 <= D0 -> 0 <= J0 -> 0 <= d -> 0 < s -> 1 <= t0 ->
  (forall t, 1 <= t <= t0 -> moment (err t) (t*s) u Cp) ->
  (forall t, 1 <= t <= t0 -> sup0 (err t) (t*s) u Cb) ->
  aer_weighted_configuration.
Proof.
move=> geo chart qa Dn jn dn sp one mom high.
have [_ [_ [_ [_ [_ [integral [_ [_ smooth]]]]]]]] := geo.
have cont x (ux : U x) := aer_class_one_continuous_at smooth ux.
have cq := @euclidean_closed_metric_ball_compact R m a (32*(t0*s)).
have inc : disk t0 `<=` Q.
  move=> y hy; apply: (le_trans (ltW hy)).
  apply: (ler_peMl (ltW (mulr_gt0 (lt_le_trans ltr01 one) sp))).
  by rewrite ler1n.
split.
- move=> z z2 limit.
  exact (aer_gaussian_integrated_moment chart cq qa inc integral.1 (aer_tube_open tube) cont
    Dn jn dn sp one z2 limit mom).
exact (aer_gaussian_support chart (subset_trans inc qa) Dn jn dn sp one high).
Qed.
End WeightedConfiguration.
