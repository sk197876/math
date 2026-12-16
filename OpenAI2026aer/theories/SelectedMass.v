(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The two masses in the scalar estimate on the selected balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests.
From OpenAI2026aer Require Import LocalStationarity ProjectionMass.
From OpenAI2026aer Require Import RadialKernel RadialWeights PositivePower.
From Federer Require Import NormClassZeroTopology ScalarNormExtendedEmbedding
  EuclideanDistributionMeasureContext InnerNormedTopology RadonBorelRegularity
  MeasureSupport TopologicalProductMaps FiniteInnerPairingMeasurable.
From Allard Require Import AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian VariationContinuity.
From OpenAI2026aer Require Import WeightedStationarity.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import RadialField TubeStationarity.
From OpenAI2026aer Require Import TubeRadialIntegral.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.

From mathcomp Require Import realfun normedtype.
From Federer Require Import MetricSubsetBackground InnerNormedTopology RealMetricBackground
  MeasureUP MeasureBasic MeasureSupport MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From OpenAI2026aer Require Import TubeTilt CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian ChartLocal BorelJacobian.
From OpenAI2026aer Require Import VariationContinuity ScaledVariation BundleIntegrals.
From Allard Require Import AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import RadialProjection NormalFlux NormalTrace IntegralCauchy
  WeightIdentity WeightComparison NormalError.
From OpenAI2026aer Require Import NormalTest ProjectedRadius BaseDistance RadialShape.
From Federer Require Import RadonSupport.
From OpenAI2026aer Require Import TubeMoments.
From OpenAI2026aer Require Import RadialLift StressReplacement.
From OpenAI2026aer Require Import RadialStress VariationError TiltSpectrum
  HorizontalError TiltDeviation.
From Federer Require Import MeasurePushforward MeasureSubsetIntegral HausdorffMeasure.
From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import HorizontalTest BaseWeight MassExcess MassLinear RealIntegrals.
From OpenAI2026aer Require Import HorizontalBalance.
From OpenAI2026aer Require Import NormalFrequency HorizontalIdentity HorizontalRatio.
From OpenAI2026aer Require Import HorizontalFrequency HeightFrequency HalfGradient
  FrequencyBounds CollarRatios.
From OpenAI2026aer Require Import FrequencyTube FrequencyErrors.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import TubeEstimates RadialDifferentiation TubeRates
  InwardBootstrap InwardRates.
From OpenAI2026aer Require Import TubeScale.
From Federer Require Import MeasureRestriction.
From OpenAI2026aer Require Import TubeInward InnerTube InfluenceMass
  InwardRadii PositiveHeight.
From Federer Require Import MeasureDensity.
From OpenAI2026aer Require Import TubePositive TubeSelectedEnergy HeightScale.
From OpenAI2026aer Require Import WeightedImage SelectedBudget.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectedMass.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Variables (S K : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation disp := (fun x : X => x-P x).
Local Notation dz := (fun z : L => disp (pos z)).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Variables (W : set X) (s rho : X -> R) (u : X -> E).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Local Notation surface := (aer_tube_manifold tube).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation bdist := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variable p : nat.
Hypothesis p4 : (4 <= p)%N.
Local Notation J := (Hom E (Hom E E)).
Variable Xi : E -> J.
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation cost := (3*k * Num.sqrt (m%:R:R)).
Local Notation coef0 := (2 * p%:R+4:R).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Variables (Z : E -> E) (DZ D : E -> Hom E E).
Local Notation lift := (@aer_lift R n S Xi Z).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation weight := (@aer_tube_weight R n m S U Xi D true).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation div y := (IP (DZ y) (tau y)).
Local Notation lc := (@aer_horizontal_constant R m k).

Variable qN : nat.
Local Notation q := (qN%:R:R).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation nu := (measure_pushforward P mu).
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation defect y := (div y-m%:R).
Hypotheses (ow : open W) (kw : K `<=` W)
  (field : is_norm_class_one_field N N setT Z DZ)
  (tang : forall y, S y -> norm_tangent_cone N S y (Z y))
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y).
Variable Q : R.
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (stationary : var0).
Variables (D0 c C0 c1 : R).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation wc := (aer_trace_coefficient (m%:R:R) k*(1+C0)).
Local Notation hq := (26*k+4*Q).
Local Notation hl := ((m%:R+6)*(24*k)+(4 * m%:R+8)*hq).
Local Notation err := (aer_frequency_error_coefficient m%:R k Q wc hl cost coef0).
Local Notation hor := (c+(lc*(1+C0)+(lc+Q))).
Hypotheses (q0 : 0 <= Q) (c0 : 0 <= c) (cw : 0 <= C0) (dpos : 0 <= D0).
Local Notation exp := (@RealExponential.exponential R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation r w := (exp (-w)).
Local Notation a w := (exp (m%:R*w)).
Local Notation far w := (forall y, S y -> ~ K y -> (r w)^+2 <= s y).
Local Notation at_scale := (aer_tube_values V s rho u tube F p q).
Local Notation T0 := (fun z : L => t (pos z)).
Local Notation m0 w y := ((r w)^+2 * (a w*aer_phi p (r w) (s y))).
Local Notation g w H0 := (((-2*w-log H0)^+20)^-1).
Variables (B1 J1 alpha K1 : R).
Local Notation common := (Num.max (Num.max B1 c1)
  (Num.max cost (Num.max hor (hl+2*wc)))).
Local Notation scale := (aer_tube_scale V S W s rho p Xi DZ D q Q D0 c C0 c1
  B1 J1 alpha K1).
Local Notation disk t0 := [set z : L | T0 z < t0^+2].
Local Notation inner t0 f y :=
  (is_measure_integral (measure_restrict V (disk t0)) (real_total_integrand f) y%:E).
Local Notation square := (fun z : L => (N (dz z))^+2).
Local Notation proj f := (measure_pushforward base (measure_with_density V (real_total_integrand f))).
Local Notation ball t0 := (S `&` [set y | s y < t0^+2]).
Local Notation tilt := (aer_tube_tilt tube).

Local Notation energy := (aer_unweighted_energy V s tube Xi D).
Local Notation total Z0 := (proj tilt Z0 + proj weight Z0)%E.
Local Notation big r0 := (ball (3*r0/4)).
Local Notation rho0 r0 H0 := (H0/r0^+2*r0^+m).
Local Notation test y := ((q%:E * Ha y)%E).

(** Source for [aer_selected_projected_bound]: blueprint in:finish,
    eq:in:selectedenergy. The projected energy bound holds for every
    subset of the larger ball. *)
Lemma aer_selected_projected_bound (r0 H0 M : R) :
  0 < r0 -> energy r0 H0 M ->
  forall Z0, Z0 `<=` big r0 -> (total Z0 <= (M*rho0 r0 H0)%:E)%E.
Proof.
move=> rp raw Z0 sub.
destruct raw as [B [T1 [G [ib it ig sum]]]].
have mt := @aer_weighted_image_measure R L X V var.1 base tilt
  (aer_tube_tilt_nonnegative tube).
have mg := @aer_weighted_image_measure R L X V var.1 base weight
  (@aer_tube_weight_nonnegative R n m S U Xi D true).
have b0 : 0 <= B.
  have m1 := measure_restrict_is_measure var.1 (disk (3*r0/4)).
  apply: (aer_real_integral_nonnegative m1 ib).
  apply: (measure_almost_everywhere_mono m1 _ (measure_almost_everywhere_true m1))=> z _.
  exact: sqr_ge0.
apply: (le_trans (leeD (measure_mono mt sub) (measure_mono mg sub))).
rewrite it ig -EFinD lee_fin.
have low := le_trans (ler_wpDl b0 (lexx _)) sum.
rewrite [r0^+2*_]mulrC -ler_pdivlMr ?exprn_gt0 // in low.
apply: (le_trans low).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_selected_scalar_mass]: blueprint in:finish,
    eq:in:influencemass. Apply the mass bound of Lemma 2.5 to a
    subset of the smaller ball and use the projected energy on the
    larger ball. *)
Lemma aer_selected_scalar_mass (r0 H0 M C : R) (Z0 : set X) :
  0 < r0 -> 0 <= C -> energy r0 H0 M ->
  (nu Z0 <= test Z0+C%:E*total (big r0))%E ->
  (nu Z0 <= test Z0+(C*M*(H0/r0^+2)*r0^+m)%:E)%E.
Proof.
move=> rp cp en mass0.
have bound := aer_selected_projected_bound rp en (@subset_refl X (big r0)).
have cp' : (0 <= C%:E)%E by rewrite lee_fin.
have step := le_trans mass0 (leeD (lexx _) (lee_wpmul2l cp' bound)).
by rewrite -EFinM !mulrA in step *.
Qed.

End SelectedMass.
