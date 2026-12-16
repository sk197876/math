(** OpenAI (2026), Lemma 7.2. The divergence and normal component of the chord. *)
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
  HorizontalError TiltDeviation HeightVectorBounds MassExcess MassLinear RealIntegrals LiftBlocks HorizontalContraction.

From Federer Require Import MeasurePushforward MeasureSubsetIntegral HausdorffMeasure.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import TraceDefinition HomSpaceTopology.
From Allard Require Import AllardOrthogonalProjectors.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureHorizontalTrace.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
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
Variable c : X.
Local Notation rho := (fun x : X => N (x-c)).
Local Notation s := (fun x : X => (rho x)^+2).
Local Notation u := (fun x : X => (rho x)^-1 *: tau x (x-c)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).
Local Notation t := (fun x : X => s (P x)).
Hypothesis var : allard_local_varifold V.
Variable r : R.
Local Notation p := 4%N.
Local Notation a := (1:R).
Hypothesis r0 : 0 < r.
Local Notation f z := (a* aer_phi p r (t (pos z))).
Local Notation g z := (a* aer_psi p r (t (pos z))).
Local Notation tilt := (aer_tube_tilt tube).
Variables (Z : E -> E) (DZ : E -> Hom E E).
Local Notation div y := (IP (DZ y) (tau y)).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation nu := (measure_pushforward P mu).
Variable q : R.
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation m0 y := (r^+2 * (a* aer_phi p r (s y))).
Local Notation m1 y := (a* aer_psi p r (s y)* s y).
Local Notation m2 := (fun y : X => a* aer_psi p r (s y)*(N (Z y))^+2).
Local Notation err := (fun y : X => m0 y * (div y-m%:R) + a* aer_psi p r (s y)*(s y-(N (Z y))^+2)).
Local Notation basis := (@coordinate_basisP R n).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) E (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Q := (1+k^+2).
Hypotheses (r1 : r <= 1)
  (zrad : forall y, S y -> Z y = tau y (y-c))
  (grad : forall y, S y -> rho y <= r -> ON (G0 y-tau y) <= k^+2* r^+2)
  (normal : forall y, S y -> rho y <= r -> N (y-c-tau y (y-c)) <= k* r* rho y).

(** Source for [aer_failure_horizontal_gradient]: blueprint
    eq:ce:limitidentities. The same constant controls the
    derivative and the quadratic error after projection. *)
Lemma aer_failure_horizontal_gradient y :
    S y -> s y < r^+2 ->
    ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q* r^+2.
Proof.
move=> sy sm.
have small : rho y <= r.
  by rewrite -(ler_sqr (inner_norm_nonnegative hB _) (ltW r0)); exact (ltW sm).
have val := grad sy small.
split; last by apply: (le_trans val); apply: ler_wpM2r; rewrite ?sqr_ge0 ?lerDr ?ler01.
have one : ON (tau y) <= 1.
  apply: (@hom_operator_norm_least R E E B B hB hB n _ basis _ _ ler01)=> v; rewrite mul1r.
  exact (aer_projected_length (aer_tangent_plane surface sy) v).
apply: (le_trans (hom_operator_norm_sub_bound hB hB basis (tau y) (G0 y))).
exact (lerD one (le_trans val (ler_piMr (sqr_ge0 k) (exprn_ile1 2 (ltW r0) r1)))).
Qed.

(** Source for [aer_failure_horizontal_trace]: blueprint ce:failed,
    eq:ce:limitidentities. Take the trace of the tangential
    derivative and use the orthogonal decomposition of the chord. *)
Lemma aer_failure_horizontal_trace y :
    S y -> rho y <= r ->
    `|div y-m%:R| <= n%:R*(k^+2* r^+2) /\
    `|s y-(N (Z y))^+2| <= k^+2* r^+4.
Proof.
move=> sy near.
pose T0 := aer_tangent_plane surface sy.
have [idemp sym size] := projection_grassmannP T0.
have eqn : (set_val T0 : Hom E E) = tau y := aer_tangent_planeE _ _.
have trace : tr (G0 y-tau y) = div y-m%:R.
  by rewrite /aer_horizontal_test -eqn linearB (aer_tangent_block_trace T0) size.
split.
- rewrite -trace; apply: (le_trans (aer_ambient_trace_bound _)).
  exact (ler_wpM2l (ler0n R n) (grad sy near)).
have sq : s y-(N (Z y))^+2 = (N (y-c-tau y (y-c)))^+2.
  rewrite (zrad sy) -eqn (allard_2_3_2 (projection_grassmannP T0)) !inner_norm_sqr.
  exact (esym (aer_tilt_formE T0 (y-c) (y-c))).
have kn := aer_tube_curvature tube.
have close := le_trans (normal sy near) (ler_wpM2l (mulr_ge0 kn (ltW r0)) near).
have le := lerXn2r 2 (inner_norm_nonnegative hB _)
  (mulr_ge0 (mulr_ge0 kn (ltW r0)) (ltW r0)) close.
rewrite sq (ger0_norm (sqr_ge0 _)); apply: (le_trans le).
have same : (k* r* r)^+2 = k^+2* r^+4 by ring.
by rewrite same.
Qed.
End FailureHorizontalTrace.
