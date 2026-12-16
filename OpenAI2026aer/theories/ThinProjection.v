(** OpenAI (2026), Lemma 8.1.
    The radial part of the stress on the tube. *)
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

From Federer Require Import HomOperatorNorm.
From OpenAI2026aer Require Import TiltSpectrum ThinStress ThinWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ThinProjection.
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
Local Notation j z := (aer_radial_defect (inc z).2 (u (base z))).
Local Notation rr z := ((bdist (pos z))^+2).
Local Notation rad z := (g z * rr z).
Variables (d h : R) (phi : X -> R).
Local Notation c := (2*(2*(k*(d*r)))^+2).
Local Notation part z := (a*phi (base z)).

(** Source for [aer_thin_projection]: blueprint in:collar,
    after eq:in:thinmass. Apply the estimate for the inverse
    shape operator at the point of projection. *)
Lemma aer_thin_projection (z : L) :
  N (dz z) <= d*r -> j z <= 2*b z+c*tilt z.
Proof.
move=> height.
have ux : U (pos z) := set_valP z.
have sy := aer_tube_range tube ux.
have wy := aer_distance_domain dist ux.
pose Q := @aer_tangent_plane R n m S (base z) surface sy.
have [b0 form] := @allard_2_5_1_local_second_fundamental_form R n m S
  (base z) surface sy.
have [A [L0 [toS fixed sym pair [curvature small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube (pos z) ux (F (pos z))
    (norm_class_one_differential dp ux) b0 form.
have tangent := aer_distance_tangent dist sy wy.
have diff := @aer_thin_stress R n m A L0 small inv inv' Q toS fixed sym (inc z).2 _
  tangent (aer_base_unit dist sy wy).
rewrite formula hom_compE tangent.
apply: (le_trans diff).
rewrite lerD2l.
apply: (ler_wpM2r (aer_tube_tilt_nonnegative tube z)).
apply: (ler_wpM2l (ler0n R 2)).
have [/andP[_ ck'] _] := aer_tube_form_norm tube ux form.
have upper := le_trans curvature (ler_wpM2r (inner_norm_nonnegative hB _) ck').
have le := ler_wpM2l (ler0n R 2) (le_trans upper
  (ler_wpM2l (aer_tube_curvature tube) height)).
have a0 : 0 <= 2 * euclidean_operator_norm A := mulr_ge0 (ler0n R 2) (hom_operator_norm_nonnegative _ _ _ A).
exact (lerXn2r 2 a0 (le_trans a0 le) le).
Qed.
Hypotheses (a0 : 0 <= a) (h0 : 0 <= h)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    N (disp x) <= d*r)
  (weight : forall y, S y -> W y -> 0 <= phi y <= aer_phi p r (s y))
  (thin : forall y, S y -> W y -> 0 < phi y -> r^+2-s y <= 16*h*s y).

(** Source for [aer_thin_projection_weight]: blueprint in:collar,
    after eq:in:thinmass. The displacement bound is only needed
    in the open ball. *)
Lemma aer_thin_projection_weight z :
  measure_support V z ->
  r^+2 * (part z*j z) <= 32*h*(rad z*b z)+c*(r^+2*(f z*tilt z)).
Proof.
move=> sz.
have [ux sx] := aer_bundle_support var sz.
have sy := aer_tube_range tube ux.
have wy := aer_distance_domain dist ux.
have sq := aer_distance_square dist sy wy.
have arg0 : 0 <= t (pos z) by rewrite /= sq sqr_ge0.
have p2 := leq_trans (erefl true : (2 <= 4)%N) p4.
have dom := weight sy wy.
have tp := aer_tube_tilt_nonnegative tube z.
have bp := (andP (aer_radial_defect_bounds (inc z).2 (v (pos z)))).1.
have cp := mulr_ge0 (ler0n R 2) (sqr_ge0 (2*(k*(d*r)))).
case: (ltP (t (pos z)) (r^+2))=> [inside|edge].
- have upper := aer_thin_projection (height ux sx inside).
  have le := aer_thin_stress_weight p2 r0 arg0 h0 dom (thin sy wy) a0 bp tp cp upper.
  by rewrite /= sq in le *.
have p1 := leq_trans (erefl true : (1 <= 2)%N) p2.
have zero : phi (base z) = 0.
  apply/eqP; rewrite eq_le andbC.
  by rewrite (aer_phi_outside p1 r0 edge) in dom.
by rewrite zero (aer_phi_outside p1 r0 edge) (aer_psi_outside p2 r0 edge)
  !mulr0 !mul0r !mulr0 addr0.
Qed.

(** Source for [aer_thin_projection_integral]: blueprint in:collar,
    after eq:in:thinmass. The powers of the radius in the two
    integrals are those in eq:in:variables. *)
Theorem aer_thin_projection_integral (J0 R0 E0 : R) :
  int (fun z => r^+2*(part z*j z)) J0 ->
  int (fun z => rad z*b z) R0 ->
  int (fun z => r^+2*(f z*tilt z)) E0 ->
  J0 <= 32*h*R0+c*E0.
Proof.
move=> ji ri ei.
apply: (aer_real_integral_le_ae var.1 ji (real_total_integral_add var.1
  (real_total_integral_scale var.1 (32*h) ri) (real_total_integral_scale var.1 c ei))).
apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V)
  _ _ (radon_support_complement_null var.1 var.2))=> z sz.
exact (aer_thin_projection_weight sz).
Qed.
End ThinProjection.
