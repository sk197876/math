(** OpenAI (2026), Lemma 7.2. The derivative of the mass excess. *)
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
  HorizontalError TiltDeviation HeightVectorBounds MassExcess MassLinear RealIntegrals FailureHorizontalBalance FailureHorizontalTrace FailureHorizontalTest FailureRadialStress.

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

Section FailureHorizontalIdentity.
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
Variables (F : E -> Hom E E) (Xi : E -> Hom E (Hom E E)) (d : R).
Local Notation D := (fun _ : E => (0 : Hom E E)).
Local Notation weight := (@aer_tube_weight R n m S U Xi D true).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation rad z := (g z * t (pos z)).
Local Notation cost := (3* k * Num.sqrt (m%:R:R)).
Local Notation lc := (@aer_horizontal_constant R m k).
Local Notation ec := (@aer_horizontal_tilt_coefficient R m k (1+k^+2) d r).
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dp : is_norm_class_one_field N N U P F)
  (proper : @aer_proper_on_support R n m U V P S)
  (stationary : var0) (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (r1 : r <= 1)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d* r)
  (grad : forall y, S y -> rho y <= r -> ON (G0 y-tau y) <= k^+2* r^+2)
  (radial : @aer_squared_radius R n U t (fun x => rho (P x)) v).

(** Source for [aer_failure_horizontal_subtract]: blueprint ce:failed,
    eq:ce:limitidentities. Subtract the errors of the two tests and
    the error of the reference integral. *)
Lemma aer_failure_horizontal_subtract (A E0 R0 M0 W0 I0 dA B0 B1 h h1 : R) :
  dA-2*A-B0 = M0-I0 ->
  -h <= M0-W0-(I0-E0) -> -h1 <= W0-R0 -> -B1 <= B0 ->
  2*A-E0+R0-(B1+h+h1) <= dA.
Proof. by move=> e e1 e2 e3; lra. Qed.

(** Source for [aer_failure_horizontal_identity]: blueprint ce:failed,
    eq:ce:limitidentities. Apply stationarity to the lifted
    chord field and estimate its stress with the uncorrected
    second moment. Only the signed error uses the local count. *)
Theorem aer_failure_horizontal_identity (A B0 M dA E0 L0 H0 R0 B1 : R) :
  0 <= H0 ->
  mass (fun y => m0 y) A -> mass (fun y => m1 y) M ->
  mass (fun y => err y) B0 -> `|B0| <= B1 ->
  int (fun z => r^+2*(f z * weight z)) L0 ->
  int (fun z => r^+2*(f z * tilt z)) E0 ->
  int (fun z => g z * (N (dz z))^+2) H0 ->
  int (fun z => rad z * b z) R0 ->
  dA = (2-m%:R)* A + M ->
  2* A-E0+R0-(B1+lc* L0+ec* E0+cost* r* Num.sqrt (R0* H0)) <= dA.
Proof.
move=> hn ia im ib ibs li ei hi ri rate.
have outside x (ux : U x) := @far (P x) (aer_tube_range tube ux).
have [Y [M0 [W0 [dy mi wi ji]]]] := @aer_failure_radial_stress_integral R n m U V
  S K k tube c F dp Xi setT Z tensor (fun _ _ => I) (fun y sy _ => @zrad y sy)
  var proper ck ks a r r0 radial outside DZ field stationary high.
have [I0 ii] := @aer_failure_radial_divergence R n m U V S K k tube c F dp Z
  var proper ck ks a r r0 radial outside DZ field.
have balance := @aer_failure_horizontal_balance R n m U V S K k c tube var r r0
  Z DZ q ck ks far field tang zrad A B0 M M0 I0 dA ia im ib mi ii rate.
have cap := @aer_failure_horizontal_gradient R n m U S k c tube r r0 DZ r1 grad.
have err0 := @aer_failure_horizontal_error R n m U V S k c tube var r r0 Xi tensor
  Z DZ Y d (1+k^+2) mn high dh curv tang zrad field dy r1 height cap L0 E0 I0 (M0-W0)
  li ei ii ji.
have [_ rep] := @aer_failure_radial_stress_bound R n m U V S k tube c F dp Xi
  tensor var a r r0 H0 R0 W0 ler01 hn hi ri wi.
have below (x y : R) : `|x| <= y -> -y <= x.
  by rewrite ler_norml; move/andP=> [].
have e1 := @below _ _ err0.
have e2 := @below _ _ rep.
have e3 := @below _ _ ibs.
rewrite -[B1+lc* L0+ec* E0]addrA.
exact: (aer_failure_horizontal_subtract balance e1 e2 e3).
Qed.
End FailureHorizontalIdentity.
