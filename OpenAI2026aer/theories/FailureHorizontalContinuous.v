(** OpenAI (2026), Lemma 7.2. Continuity of the multiplier on the graph. *)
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
  HorizontalError TiltDeviation HeightVectorBounds MassExcess MassLinear RealIntegrals InwardDual RadialIntegrability.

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

Section FailureHorizontalContinuous.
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
Hypothesis field : is_norm_class_one_field N N setT Z DZ.
Local Notation test := (@aer_inward_continuous R X S (fun _ => 0) 1).

(** Source for [aer_failure_horizontal_continuous]: blueprint ce:failed,
    eq:ce:limitidentities. The signed variation estimate uses
    continuity only on the surface, including the centre. *)
Theorem aer_failure_horizontal_continuous :
    test (fun y => m0 y) /\ test (fun y => err y).
Proof.
have [cs _] := @aer_radius_square_smooth R n c.
have cont : test s.
  move=> A y cy _ _ z; exact (continuous_comp (cy z)
    (@aer_scalar_continuous_at R n setT s (y z) (norm_class_continuous (cs 1%N)) I)).
have phi j : test (fun y => aer_phi j r (s y)).
  move=> A y cy sy small z.
  exact (continuous_comp (cont A y cy sy small z)
    (@aer_radial_kernel_continuous R j (r^+2)^-1 (s (y z)))).
have mass0 := aer_inward_continuous_scale (c:=r^+2) (aer_inward_continuous_scale (c:=a) (phi p)).
have psi0 := aer_inward_continuous_scale (c:=a)
  (aer_inward_continuous_scale (c:=2* p%:R) (phi p.-1)).
have cd : test (fun y => div y).
  move=> A y cy into _; exact (@aer_divergence_continuous R n m S Z DZ surface field A y cy into).
have cm : test (fun _ => m%:R) by move=> A y _ _ _ z; exact: cvg_cst.
have cz : test (fun y => N (Z y)).
  have norm : continuous (fun q : X => (N q : line)) := norm_continuous.
  move=> A y cy _ _ z; exact (continuous_comp (continuous_comp (cy z)
    (@aer_class_one_continuous_at R n setT Z DZ field (y z) I)) (norm (Z (y z)))).
have sq : test (fun y => (N (Z y))^+2).
  by rewrite (funext (fun x : X => expr2 (N (Z x)))); exact (aer_inward_continuous_mul cz cz).
have first := aer_inward_continuous_mul mass0 (aer_inward_continuous_sub cd cm).
have second := aer_inward_continuous_mul psi0 (aer_inward_continuous_sub cont sq).
split; first exact mass0.
move=> A y cy into small z.
exact (@continuousD R R^o A _ _ z (first A y cy into small z) (second A y cy into small z)).
Qed.
End FailureHorizontalContinuous.
