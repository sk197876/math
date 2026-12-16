(** OpenAI (2026), Lemma 7.2. The chord term in the horizontal identity. *)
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
  HorizontalError TiltDeviation HeightVectorBounds MassExcess MassLinear RealIntegrals FailureBaseWeight.

From Federer Require Import MeasurePushforward MeasureSubsetIntegral HausdorffMeasure.
From Allard Require Import AllardLocalIntegralDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureHorizontalBalance.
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
Hypotheses (ck : compact K) (ks : K `<=` S)
  (far : forall y, S y -> ~ K y -> r^+2 <= s y)
  (field : is_norm_class_one_field N N setT Z DZ)
  (tang : forall y, S y -> norm_tangent_cone N S y (Z y))
  (zrad : forall y, S y -> Z y = tau y (y-c)).

(** Source for [aer_failure_horizontal_balance]: blueprint ce:failed,
    eq:ce:limitidentities. The signed error consists of the
    divergence error and the square of the normal projection
    of the chord. The reference integral vanishes exactly. *)
Theorem aer_failure_horizontal_balance (A B0 M M0 I0 dA : R) :
  mass (fun y => m0 y) A -> mass (fun y => m1 y) M ->
  mass (fun y => err y) B0 ->
  int (fun z => m2 (base z)) M0 ->
  int (fun z => r^+2*(f z * div (base z))) I0 ->
  dA = (2-m%:R)* A + M ->
  dA-2* A-B0 = M0-I0.
Proof.
move=> ia im ib mi ii rate.
have mn : is_measure nu := measure_pushforward_is_measure P (local_varifold_weight_is_measure var).
have hm := @hausdorff_measure_is_measure R X m.
have sub := aer_mass_linear mn hm 1 (-m%:R) im ia.
have total := aer_mass_linear mn hm 1 (-1) sub ib.
have signed : mass (fun y => m2 y - m0 y* div y) (dA-2* A-B0).
  rewrite rate; move: total; congr (mass _ _); last by ring.
  by apply: funext=> y; ring.
apply: (aer_mass_excess_unique signed).
exists (M0-I0),0; split; last by rewrite mulr0 subr0.
- apply: (@aer_real_pushforward R L V var.1 X base _ _).
  have diff := real_total_integral_subtract var.1 mi ii.
  move: diff; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite -[r^+2 * _ * _]mulrA.
have zero := @aer_failure_base_integral R m n S surface K ck ks c Z DZ
  field tang zrad p r isT r0 far a.
move: zero; congr (is_measure_subset_integral _ _ (real_total_integrand _) _).
by apply: funext=> y; rewrite -[r^+2 * _ * _]mulrA.
Qed.
End FailureHorizontalBalance.
