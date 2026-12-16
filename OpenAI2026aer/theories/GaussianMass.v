(** OpenAI (2026), Corollary 2.8, the estimate for the signed
    mass excess. See blueprint eq:lt:weighted-scalar. *)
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

From Federer Require Import RadonBorelRegularity MetricClosedBalls
  MeasureScaleBorelRegular RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import MassVariation TotalVariation DilationVariation
  DilationMeasure CoordinateBorel GaussianRadius GaussianKernel GaussianCover.

From OpenAI2026aer Require Import PatchVariation ChartVariation
  GaussianPacking GaussianChart.
From mathcomp Require Import finmap cardinality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianMass.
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
Variable q : nat.
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation exp := (@RealExponential.exponential R).

(** Source for [aer_gaussian_mass_law]: blueprint eq:lt:weighted-scalar.
    Choose the threshold and the coefficient before the chart,
    the centre, the scale and the radius of the region. *)
Definition aer_gaussian_mass_law (t0 C : R) :=
  forall (S U : set X) (tube : @aer_nearest_tube R n m S U k)
    (Xi : E -> J) (D : E -> H) (curved : bool)
    (V : set (bundle U) -> \bar R) (P : E -> H)
    (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
    (M0 : T -> Hom T E) (C0 : E -> Hom E T) (x : Y) (s t : R),
  let F := (fun z : bundle U => point S (pt (set_val z))) in
  let proj := (fun f : bundle U -> R =>
    measure_pushforward F (measure_with_density V (real_total_integrand f))) in
  let tau := (fun Z => (proj (aer_tube_tilt tube) Z +
    proj (@aer_tube_weight R n m S U Xi D curved) Z)%E) in
  let defect := measure_pushforward (phi : X -> Y) (measure_restrict tau (psi @` Q)) in
  let G := real_total_integrand (aer_gaussian x s m) in
  let I := cb x (t*s) in
  let O := cb x ((t+1)*s) in
  let r := aer_gaussian_radius x s in
  let h := (fun y => r y/4) in
  aer_selection_tube k S Xi D curved V P ->
  is_norm_coordinate_system GN GT S W A phi psi 2%N ->
  compact Q -> Q `<=` A ->
  norm_class GT GO A M0 1%N ->
  (forall y, W y -> has_norm_differential N NT W phi y (C0 y)) ->
  (forall z, A z -> has_norm_differential NT N A psi z (M0 z)) ->
  open W -> 0 < s -> s <= L0 -> 0 <= t -> O `<=` Q ->
  aer_base_metric_bounds A M0 Q s A0 L0 ->
  (exists rho, aer_chart_variation S V Q phi psi q rho) /\
  (exists J0 : set Y, [ /\ finite_set J0, J0 `<=` I,
    (forall y z, J0 y -> J0 z -> y != z ->
      forall w, cb y (r y/24) w -> cb z (r z/24) w -> False) &
    forall z, I z -> exists y, J0 y /\ ob y (h y) z ]) /\
  forall (J0 : set Y) rho, aer_chart_variation S V Q phi psi q rho ->
  finite_set J0 -> J0 `<=` I ->
  (forall y z, J0 y -> J0 z -> y != z ->
    forall w, cb y (r y/24) w -> cb z (r z/24) w -> False) ->
  (forall z, I z -> exists y, J0 y /\ ob y (h y) z) ->
  (forall y, J0 y ->
    ((R0 (h y))%:E * tau (psi @` (ob y (r y))) <= t0%:E)%E /\
    exists e B1, aer_selected_patch k A0 S V P
      (aer_dilation_chart y (h y) A M0 W phi psi C0) (h y) e B1 q) ->
  (measure_with_density rho G I <= C%:E * measure_with_density defect G O)%E.

(** Source for [aer_corollary_2_8_mass]: OpenAI (2026),
    Corollary 2.8, first assertion. The integral beyond the
    indicated region is left as a tail. *)
Theorem aer_corollary_2_8_mass :
  (0 < m <= n)%N -> 0 <= k -> 0 < A0 -> 0 < L0 ->
  exists t0 C : R, [ /\ 0 < t0, 0 < C & aer_gaussian_mass_law t0 C ].
Proof.
move=> md kn ap lp.
have [L [t0 [ln tp law]]] := aer_patch_count_constants md kn ap lp.
pose loss := K+A0*((8+4*q%:R)*L).
have mp := exprn_gt0 m (ltr0n R 2).
have pos : 0 < loss.
  rewrite /loss; apply: ltr_pwDl.
  - by rewrite mulr_gt0 // ltr_wpDr // mulr_ge0 ?sqr_ge0 ?ltW.
  apply: (mulr_ge0 (ltW ap)); apply: (mulr_ge0 _ ln).
  by rewrite addr_ge0 ?mulr_ge0 ?ler0n.
have cp : 0 < (exp 1)^+2*loss*100^+m.
  have ep := real_exponential_positive (@RealExponential.laws R) 1.
  exact (mulr_gt0 (mulr_gt0 (exprn_gt0 2 ep) pos) (exprn_gt0 m (ltr0n R 100))).
exists t0,((exp 1)^+2*loss*100^+m); split=> //.
move=> S U tube Xi D curved V P W A Q phi psi M0 C0 x s t F proj tau defect G I O r h
  geo chart cq qa cm dc dm ow sp sl tn oq bounds.
split; first exact (aer_chart_variation_exists q geo chart cq qa cm dc dm).
split; first exact (aer_gaussian_cover x sp tn).
move=> J0 rho tv fs sub sep cover local.
exact (aer_gaussian_chart_sum geo chart cq qa cm dc dm ow sp sl oq bounds tv law
  (ltW pos) fs sub sep cover local).
Qed.
End GaussianMass.
