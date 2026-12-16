(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The frequency estimates on a nearest point tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FrequencyTube.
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
Variables (p : nat) (r a : R).
Hypotheses (p4 : (4 <= p)%N) (r0 : 0 < r)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Local Notation f z := (a*aer_phi p r (t (pos z))).
Local Notation g z := (a*aer_psi p r (t (pos z))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation factor z := (aer_radial_factor (inc z).2 (v (pos z))).
Local Notation flux z := (g z * bdist (pos z) * B (dz z) (T z (v (pos z)))).
Local Notation J := (Hom E (Hom E E)).
Variable Xi : E -> J.
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation j := (@aer_lift R n S Xi u).
Local Notation stress z := (aer_tilt_form (inc z).2 (v (pos z)) (j (pos z))).
Local Notation rr z := ((bdist (pos z))^+2).
Local Notation rad z := (g z * rr z).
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

Variable q : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation nu := (measure_pushforward P mu).
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation m0 y := (r^+2 * (a*aer_phi p r (s y))).
Local Notation m1 y := (a*aer_psi p r (s y)*(rho y)^+2).
Local Notation defect y := (div y-m%:R).
Hypotheses (ow : open W) (kw : K `<=` W)
  (far : forall y, S y -> ~ K y -> r^+2 <= s y)
  (field : is_norm_class_one_field N N setT Z DZ)
  (tang : forall y, S y -> norm_tangent_cone N S y (Z y))
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y).
Variables (d Q : R).
Local Notation ec := (@aer_horizontal_tilt_coefficient R m k Q d r).
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (a0 : 0 <= a) (r1 : r <= 1) (stationary : var0)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r)
  (grad : forall y, S y -> W y -> s y < r^+2 ->
    ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q*r^+2).
Variables (D0 c C0 c1 t0 e1 g C eta : R).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation wc := (aer_trace_coefficient (m%:R:R) k*(1+C0)).
Local Notation eps := (wc*r^+2*d^+2+2*k*(d*r)).
Local Notation hq := (26*k+4*Q).
Local Notation hl := ((m%:R+6)*(24*k)+(4 * m%:R+8)*hq).
Local Notation hh z := (a*(2 * p%:R)/r^+2*aer_psi p.-1 r (t (pos z))).
Local Notation rate z := (hh z*t (pos z)*(N (dz z))^+2*factor z).
Hypotheses (weighted : aer_weighted_curvature V S s p r a C0 (aer_mean_field Xi) normd)
  (d0 : 0 <= d <= 1) (q0 : 0 <= Q) (c0 : 0 <= c) (cw : 0 <= C0) (tpos : 0 <= t0)
  (dpos : 0 <= D0) (g0 : 0 <= g)
  (centre : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    N (disp x) <= D0*bdist x).
(** Source for [aer_frequency_tube]: OpenAI (2026), Lemma 8.2,
    blueprint in:frequency, eq:in:normalfrequency to
    eq:in:heightfrequency. The three collar estimates are those
    for the constant multiplier and for the divergence error.
    The two rates are the outward logarithmic derivatives. *)
Theorem aer_frequency_tube (A B0 M J0 dA dH E0 H0 R0 : R) :
  0 <= E0 -> 0 < H0 -> 0 <= R0 ->
  mass (fun y => m0 y) A -> mass (fun y => m1 y) M ->
  mass (fun y => m0 y * defect y) B0 ->
  int (fun z => r^+2*(f z * tilt z)) E0 ->
  int (fun z => a*aer_psi p r (t (pos z)) * (N (dz z))^+2 * factor z) H0 ->
  int (fun z => rad z * b z) R0 ->
  int (fun z => rate z) J0 ->
  dA = (2-m%:R)*A + M -> dH = J0-m%:R*H0 ->
  `|A| <= c1*(E0+r^+2*H0)+e1*R0 ->
  2*A <= E0+c1*g*(E0+H0)+c1*r^+2*H0+e1*R0 ->
  `|B0| <= r^+2*(c*(E0+r^+2*H0)+t0*R0) ->
  c1 <= C -> wc <= C -> cost <= C -> c+(lc*(1+C0)+(lc+Q)) <= C ->
  hl+2*wc*r <= C -> e1 <= eta -> eps <= eta ->
  t0+4*k*Q*d*r+cost*r*d*coef0 <= eta ->
  2*eps+(m%:R+hl*r)*d^+2*coef0 <= eta ->
  aer_frequency_estimates m%:R C r g eta (A/H0) (E0/H0)
    (Num.sqrt (R0/H0)) (dA/H0) (dH/H0).
Proof.
move=> e0 h0 u0 ia im ib ei hi ri ji ar hr mag signed collar cc wc0 kc cl hlc ee ep he le.
have /andP[dl du] := d0.
have k0 := aer_tube_curvature tube.
have mean y (sy : S y) := aer_mean_field_value mn surface tensor sy.
have [[F0 [fi _ flux0]] normal] := NormalFrequency.aer_normal_frequency dist dp
  var proper ck ks p4 r0 outside a0 dl cw height weighted stationary mean ei hi ri h0 (lexx eps).
have horizontal := aer_horizontal_frequency_tube dist dp var proper ck ks p4 r0 outside
  tensor ow kw far field tang zrad mn high dh curv a0 r1 stationary height grad
  weighted d0 q0 c0 cw tpos e0 h0 u0 ia im ib ei hi ri ar collar kc cl he.
have [Y [dy bound]] := aer_half_gradient_field tube tensor dp high curv field tang dist zrad.
have near x (ux : U x) (sx : measure_support mu x) (inside : t x < r^+2) :
    ON (Y x-tau (P x)) <= hq*r.
  have zr := le_trans (height ux sx inside) (ler_wpM2r (ltW r0) du).
  rewrite mul1r in zr.
  exact: (bound _ _ _ ux (ltW r0) r1 q0 zr inside
    (grad (aer_tube_range tube ux) (aer_distance_domain dist ux) inside).2).
have hq0 := addr_ge0 (mulr_ge0 (ler0n R 26) k0) (mulr_ge0 (ler0n R 4) q0).
have wcpos : 0 <= wc.
  by rewrite /aer_trace_coefficient mulr_ge0 ?addr_ge0 ?mulr_ge0 ?sqr_ge0 ?ler0n.
have ep0 : 0 <= eps.
  exact: (addr_ge0 (mulr_ge0 (mulr_ge0 wcpos (sqr_ge0 r)) (sqr_ge0 d))
    (mulr_ge0 (mulr_ge0 (ler0n R 2) k0) (mulr_ge0 dl (ltW r0)))).
have hh0 := aer_height_frequency_tube dist dp var proper ck ks p4 r0 outside
  stationary dy a0 hq0 dpos d0 height centre near e0 h0 u0 ep0 ei hi ri fi ji hr flux0 hlc le.
exact: (aer_frequency_ratios h0 e0 u0 g0 cc ee wc0 ep mag signed normal horizontal hh0).
Qed.
End FrequencyTube.
