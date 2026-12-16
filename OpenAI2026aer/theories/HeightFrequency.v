(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The two bounds for the logarithmic height derivative. *)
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
From Federer Require Import HomOperatorNorm.
From OpenAI2026aer Require Import HeightCalculus HeightProduct HeightCancellation
  HeightVectorBounds HeightTestTrace.
From OpenAI2026aer Require Import HeightSize.
From OpenAI2026aer Require Import HeightDerivative RadialIntegrability.
From OpenAI2026aer Require Import HeightMoments.
From OpenAI2026aer Require Import HeightStationarity.
From OpenAI2026aer Require Import HeightIntegral HeightRatio NormalFrequency.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightFrequency.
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
Local Notation A := (fun x : X => bdist x *: v x).
Local Notation q := (fun x : X => (N (A x))^+2).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation G := (projection_grassmann R n m).
Local Notation proj Q := (set_val (Q : G) : Hom E E).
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
Local Notation h z := (a*(2 * p%:R)/r^+2*aer_psi p.-1 r (t (pos z))).
Local Notation J z := (h z*t (pos z)*(N (dz z))^+2*factor z).
Hypothesis stationary : var0.
Variable Y : E -> Hom E E.
Hypothesis da : is_norm_class_one_field N N U A Y.
Variables C d delta : R.
Local Notation l := ((m%:R+6)*(24*k)+(4 * m%:R+8)*C).
Hypotheses (a0 : 0 <= a) (c0 : 0 <= C) (d0 : 0 <= d)
  (d1 : 0 <= delta <= 1)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    N (disp x) <= delta*r)
  (centre : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    N (disp x) <= d*bdist x)
  (grad : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    ON (Y x-tau (P x)) <= C*r).

(** Source for [aer_height_frequency_tube]: OpenAI (2026),
    Lemma 8.2, blueprint in:frequency, eq:in:heightfrequency.
    The constants W0 and eps occur in the estimate of the
    normal flux. *)
Theorem aer_height_frequency_tube (E0 H0 R0 F0 J0 dH W0 eps C0 eta : R) :
  0 <= E0 -> 0 < H0 -> 0 <= R0 -> 0 <= eps ->
  int (fun z => r^+2*(f z * tilt z)) E0 ->
  int (fun z => g z * (N (dz z))^+2 * factor z) H0 ->
  int (fun z => g z * (bdist (pos z))^+2 * b z) R0 ->
  int (fun z => flux z) F0 -> int (fun z => J z) J0 ->
  dH = J0-m%:R*H0 ->
  `|E0-F0| <= W0*r^+2*H0+eps*E0 ->
  l+2*W0*r <= C0 -> 2*eps+(m%:R+l*r)*delta^+2*(2 * p%:R+4) <= eta ->
  -m%:R <= dH/H0 <= 2*(E0/H0)+C0*r+eta*(E0/H0+R0/H0).
Proof.
move=> e0 h0 u0 ep ei hi ri fi ji rate err lc ee.
have /andP[dpos dh] := d1.
have [_ [G0 [_ gi _ upper]]] := aer_tube_weight_comparison dist dp var proper ck ks
  p4 r0 outside a0 dpos height ei hi ri.
have small x (ux : U x) (sx : measure_support mu x) (inside : t x < r^+2) :
    [ /\ N (disp x) <= r, N (disp x) <= d*bdist x & ON (Y x-tau (P x)) <= C*r ].
  split; [|exact: centre ux sx inside|exact: grad ux sx inside].
  apply: (le_trans (height ux sx inside)).
  by rewrite -[leRHS]mul1r; exact: (ler_wpM2r (ltW r0) dh).
have bound := aer_height_integral tube dist dp var proper ck ks p4 r0 outside
  stationary da a0 c0 d0 small ji gi fi.
have k0 := aer_tube_curvature tube.
have l0 : 0 <= l by rewrite addr_ge0 ?mulr_ge0 ?addr_ge0 ?mulr_ge0 ?ler0n.
exact: (aer_height_ratio (ler0n R m) l0 (ltW r0) (ler0n R p) e0 u0 h0 ep
  lc ee upper err bound rate).
Qed.
End HeightFrequency.
