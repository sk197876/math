(** OpenAI (2026), Corollary 2.8. The Gaussian integral for
    each admissible order of the moment. *)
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
  PolynomialDilations ProjectedBorel CoordinateBorel GaussianMoments.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianMomentBound.
Variables (R : realType) (m : nat).
Local Notation pow := (@real_power R).

(** Source for [aer_gaussian_growth_law]: blueprint eq:lt:polynomial-dilation.
    One coefficient for all the measures with a given growth exponent. *)
Definition aer_gaussian_growth_law (J K : R) :=
  0 < K /\ forall (X : metricType R) (mu : set X -> \bar R) (x : X) (s A T : R),
    is_measure mu -> (forall Z0, borel_set Z0 -> measure_measurable mu Z0) ->
    0 < s -> 0 <= A -> 1 <= T ->
    (forall t, 1 <= t <= T -> (mu (metric_open_ball x (t*s)%R) <= (A * pow t J * s^+m)%:E)%E) ->
    (measure_with_density mu (real_total_integrand (aer_gaussian x s m))
      (metric_open_ball x (T*s)%R) <= (K*A)%:E)%E.

(** Source for [aer_gaussian_moment_coefficient]: blueprint
    eq:lt:polynomial-dilation. The exponent in the growth bound
    includes the volume factor. *)
Definition aer_gaussian_moment_coefficient (J z : R) :=
  xget 0 (aer_gaussian_growth_law ((1+J)*z+m%:R)).

(** Source for [aer_gaussian_moment_law]: blueprint
    eq:lt:polynomial-dilation. *)
Lemma aer_gaussian_moment_law (J z : R) :
  0 <= J -> 0 < z -> aer_gaussian_growth_law ((1+J)*z+m%:R)
    (aer_gaussian_moment_coefficient J z).
Proof.
move=> jn zp.
exact (@xgetPex _ 0 _ (aer_gaussian_growth m (aer_polynomial_order m jn zp))).
Qed.
End GaussianMomentBound.
Section IntegratedMoment.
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
Variables (W : set X) (A Q : set Y) (phi : E -> T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Variables (u : listQ) (z : R).
Local Notation f := (fun x : X => pow (dist u x) z).
Local Notation Mz := (measure_pushforward p (measure_with_density weight (real_total_integrand f))).
Variables (D0 J0 d s t0 : R) (Cp : R -> R).
Local Notation err := (aer_dilation_error D0 J0 d).
Local Notation exponent := ((1+J0)*z+m%:R).
Local Notation scale := (pow (`|Cp z|*s*Num.sqrt (D0*d)) z).
Local Notation G := (aer_gaussian a s m).
Local Notation disk t := (ob a (t*s)).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (inc : disk t0 `<=` Q) (var : allard_local_varifold V) (ou : open U)
  (cont : forall x, U x -> {for x, continuous p})
  (Dn : 0 <= D0) (jn : 0 <= J0) (dn : 0 <= d) (sp : 0 < s) (one : 1 <= t0)
  (z2 : 2 < z) (limit : m%:R*(1/2-1/z) < 1)
  (mom : forall t, 1 <= t <= t0 -> moment (err t) (t*s) u Cp).

(** Source for [aer_gaussian_integrated_moment]: blueprint
    eq:lt:polynomial-dilation. The coefficient contains no
    dependence on the last dilation. *)
Theorem aer_gaussian_integrated_moment :
  let K0 := aer_gaussian_moment_coefficient m J0 z in
  let eta := aer_chart_moment S V Z0 qp psi Q phi u z in
  0 < K0 /\
  (measure_with_density eta (real_total_integrand G) (disk t0) <= (K0*scale)%:E)%E.
Proof.
move=> K0 eta.
have zp := lt_trans (ltr0n R 2) z2.
have [kp bound] := aer_gaussian_moment_law m jn zp.
have [mm bm] := aer_chart_moment_borel Z0 qp u z chart cq qa var ou cont.
split=> //.
apply: (@bound Y eta a s scale t0 mm bm sp (real_power_nonnegative _ _) one).
exact (aer_chart_moment_growth chart cq qa inc var ou cont Dn jn dn sp z2 limit mom).
Qed.
End IntegratedMoment.
