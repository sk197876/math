(** OpenAI (2026), Lemma 7.2. The four inequalities for the frequency quotient. *)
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
  HorizontalError TiltDeviation HeightVectorBounds MassExcess MassLinear RealIntegrals FailureRadialBundle FailureRadialReference FailureRadialDisk FailureRadialScalar FailureHorizontalIdentity FailureMoments.

From Federer Require Import MeasurePushforward MeasureSubsetIntegral HausdorffMeasure.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import TraceDefinition HomSpaceTopology.
From Allard Require Import AllardOrthogonalProjectors.
From Federer Require Import MetricClosedBalls MeasureRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureOutwardBounds.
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
Local Notation disk := (base @^-1` @metric_closed_ball R X c r).
Local Notation raw f b := (is_measure_integral (measure_restrict V disk) (real_total_integrand f) b%:E).
Local Notation w := (fun z : L => (N (dz z))^+2).
Local Notation H2 z := (g z* w z).
Local Notation ann z := (1*(2*4)* aer_psi 3 r (t (pos z))*(t (pos z)/r^+2)* w z).
Hypotheses (zero : forall y, S y -> aer_mean_field Xi y = 0)
  (normal : forall y, S y -> rho y <= r -> N (y-c-tau y (y-c)) <= k* r* rho y)
  (d1 : d <= 1) (meas : measure_measurable V disk).
Variables (A C W alpha eps e u0 h ell : R).
Local Notation rule := (@aer_failure_radial_rule R m n k C A W alpha eps e u0).
Local Notation outer := (A* h^+2* ell^+m).
Local Notation top := (W*(h^+2* ell^+2)* ell^+m).
Local Notation gap := (eps*(h^+2* ell^+2)).
Local Notation pc := ((n%:R+8)* k^+2).

(** Source for [aer_failure_outward_bounds]: blueprint ce:failed,
    eq:ce:limitidentities. At one radius use the same height
    and radial energy in the flux estimate and in the two
    rate identities. The error survives division by the
    volume with one prescribed coefficient. *)
Theorem aer_failure_outward_bounds A0 M H0 J0 :
    rule -> 0 < h -> 0 < ell <= u0 -> alpha* ell <= r <= ell -> 0 <= d <= u0 ->
    mass (fun y => m0 y) A0 -> mass (fun y => m1 y) M ->
    int (fun z => H2 z) H0 -> int (fun z => ann z) J0 ->
    (exists I0, raw w I0 /\ I0 <= top) ->
    (exists U0, raw tilt U0 /\ U0 <= outer) ->
    (exists B0, mass (fun y => err y) B0 /\ `|B0| <= pc* r^+4* outer) ->
    (forall N0 L0, int (fun z => r^+2*(f z* tilt z)) N0 ->
      int (fun z => r^+2*(f z* weight z)) L0 ->
      2* A0 <= N0+C* L0+(r^+2/alpha)*(e* h^+2* ell^+m)) ->
    exists N0 R0, @aer_failure_moments R m%:R gap (A0/r^+m) (H0/r^+m)
      N0 R0 (((2-m%:R)* A0+M)/r^+m) ((J0-m%:R* H0)/r^+m).
Proof.
move=> law hp ls rs ds ia im hi ji [I0 [raw0 cap]] [U0 [ui tilt0]]
  [B0 [ib ibs]] sign.
have outside x (ux : U x) := @far (P x) (aer_tube_range tube ux).
have [N0 [L0 [ni li l0]]] := @aer_failure_radial_reference R n m U V S K k tube c F
  dp var Xi proper ck ks zero radial r r0 outside I0 meas raw0.
have [R0 [F0 [ri _ [hn jn nn ln rn] _
    [sq norm ub rb deriv]]]] := @aer_failure_radial_bundle R n m U V S K k tube c F dp
  var Xi mn stationary proper ck ks tensor zero radial r d r0 outside height
  Z DZ high curv field tang zrad grad normal r1 d1 meas H0 J0 N0 L0 U0 hi ji ni li ui.
have horiz := @aer_failure_horizontal_identity R n m U V S K k c tube var r r0
  Z DZ q ck ks far field tang zrad F Xi d mn high dp proper stationary tensor dh curv
  r1 height grad radial A0 B0 M ((2-m%:R)* A0+M) N0 L0 H0 R0 _ hn ia im ib ibs li ni hi ri erefl.
have [hb jb] := @aer_failure_radial_upper R n m U V S c var 1 r ler01 r0 meas
  I0 H0 J0 raw0 hi ji.
rewrite !mulr1 in hb jb.
exists (N0/r^+m),(R0/r^+m).
exact (@law h ell r d hp ls rs ds H0 J0 N0 L0 U0 R0 F0 A0 _
  hn jn nn ln rn sq norm ub rb deriv
  (le_trans hb (ler_wpM2l (ler0n R 8) cap)) (le_trans jb (ler_wpM2l (ler0n R 48) cap))
  (le_trans l0 (ler_wpM2l (sqr_ge0 _) cap)) tilt0 (@sign _ _ ni li) horiz).
Qed.
End FailureOutwardBounds.
