(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The undifferentiated part of the horizontal lift over the
    support of the stationary varifold. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalTest.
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
Variables (Z : E -> E) (DZ D Y : E -> Hom E E).
Local Notation lift := (@aer_lift R n S Xi Z).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation weight := (@aer_tube_weight R n m S U Xi D true).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation div y := (IP (DZ y) (tau y)).
Local Notation lc := (@aer_horizontal_constant R m k).
Variables (d Q : R).
Local Notation ec := (@aer_horizontal_tilt_coefficient R m k Q d r).
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (tang : forall x, S x -> norm_tangent_cone N S x (Z x))
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y)
  (field : is_norm_class_one_field N N setT Z DZ)
  (dy : is_norm_class_one_field N N U lift Y)
  (a0 : 0 <= a) (r1 : r <= 1)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r)
  (grad : forall y, S y -> W y -> s y < r^+2 ->
    ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q*r^+2).

(** Source for [aer_horizontal_length]: blueprint in:frequency,
    after eq:in:horizontalidentity. *)
Lemma aer_horizontal_length y :
  S y -> W y -> s y < r^+2 -> N (Z y) <= r.
Proof.
move=> sy wy sm.
rewrite (aer_distance_square dist sy wy) in sm.
rewrite (zrad sy wy) inner_normZ.
case: (aer_distance_unit dist sy wy)=> [[-> _]|[pos ->]].
- by rewrite normr0 mul0r ltW.
rewrite mulr1 (ger0_norm (ltW pos)).
by rewrite -(ler_sqr (ltW pos) (ltW r0)) ltW.
Qed.

(** Source for [aer_horizontal_lift_deviation]: blueprint in:frequency,
    eq:in:horizontalidentity, last two terms. *)
Lemma aer_horizontal_lift_deviation (z : L) :
  measure_support mu (pos z) -> t (pos z) < r^+2 ->
  `|IP (Y (pos z)) (T z) - (div (base z) - tilt z)| <= lc*weight z + ec*tilt z.
Proof.
move=> sz sm.
have uz : U (pos z) := set_valP z.
have sy := aer_tube_range tube uz.
have wy := aer_distance_domain dist uz.
have [big close] := grad sy wy sm.
have diff := @aer_lift_error R n m S U k tube Xi Z tensor D mn high dh curv
  tang (pos z) (DZ (base z)) (Y (pos z)) uz (norm_class_one_differential field I)
  (norm_class_one_differential dy uz) (inc z).2.
pose plane := @aer_tangent_plane R n m S (base z) surface sy.
have close' := @aer_tilt_deviation R n m plane (inc z).2 (G0 (base z)) _ close.
have w0 : (N (dz z))^+2 + (ON (dn (base z)))^+2 <= weight z.
  rewrite /aer_tube_weight /aer_reference_weight.
  apply: lerD; first by rewrite lerDl sqr_ge0.
  exact: (lerXn2r 2 (hom_operator_norm_nonnegative hB hB (@coordinate_basisP R n) _)
    (normr_ge0 _) (hom_space_operator_le (dn (base z) : HN))).
exact: (@aer_horizontal_error R m k (N (dz z)) (tilt z) (ON (dn (base z)))
  (N (Z (base z))) (weight z) r (ON (G0 (base z))) Q d _ _ _
  (aer_tube_curvature tube) (inner_norm_nonnegative hB _)
  (aer_tube_tilt_nonnegative tube z) (hom_operator_norm_nonnegative _ _ _ _)
  (inner_norm_nonnegative hB _) (aer_horizontal_length sy wy sm) r1
  (hom_operator_norm_nonnegative _ _ _ _) big (height uz sz sm) w0 diff close').
Qed.
(** Source for [aer_horizontal_integral_error]: blueprint in:frequency,
    eq:in:horizontalidentity, last two terms. The estimate holds
    on the support. All integrands include the normalisation a. *)
Theorem aer_horizontal_integral_error (A E0 I0 J0 : R) :
  int (fun z => r^+2*(f z * weight z)) A ->
  int (fun z => r^+2*(f z * tilt z)) E0 ->
  int (fun z => r^+2*(f z * div (base z))) I0 ->
  int (fun z => r^+2*(f z * IP (Y (pos z)) (T z))) J0 ->
  `|J0-(I0-E0)| <= lc*A + ec*E0.
Proof.
move=> ai ei ii ji.
apply: (aer_real_integral_bound_ae var.1
  (real_total_integral_subtract var.1 ji (real_total_integral_subtract var.1 ii ei))
  (real_total_integral_add var.1 (real_total_integral_scale var.1 lc ai)
    (real_total_integral_scale var.1 ec ei))).
apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V)
  _ _ (radon_support_complement_null var.1 var.2))=> z sz.
have [uz sq] := @aer_bundle_support R n m U V var z sz.
have tx : 0 <= t (pos z) by rewrite (aer_distance_square dist
  (aer_tube_range tube uz) (aer_distance_domain dist uz)) sqr_ge0.
have f0 := mulr_ge0 a0 (andP (aer_phi_bounds p r tx)).1.
apply: (@aer_weighted_horizontal_error R m k (weight z) (tilt z)
  (IP (Y (pos z)) (T z)) (div (base z)) (f z) r ec f0)=> nz.
apply: (aer_horizontal_lift_deviation sq).
case: (leP (r^+2) (t (pos z)))=> // high0.
exfalso; apply: nz.
have p0 := leq_trans (erefl true : (1 <= 4)%N) p4.
by rewrite (aer_phi_outside p0 r0 high0) mulr0.
Qed.
End HorizontalTest.
