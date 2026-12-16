(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The displacement times the radial weight. *)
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
From Federer Require Import RadonSupport.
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalTest.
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
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (var : allard_local_varifold V) (stationary : var0)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variables (t rho : X -> R) (v : X -> E) (p : nat) (r : R).
Hypotheses (p3 : (3 <= p)%N) (r0 : 0 < r)
  (radial : @aer_squared_radius R n U t rho v)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Variables (a d : R) (h : X -> E) (w : X -> R).
Local Notation f z := (a*aer_phi p r (t (pos z))).
Local Notation g z := (a*aer_psi p r (t (pos z))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation wt z := (@aer_reference_weight R n S (pos z) (h (base z)) true (w (base z))).
Local Notation flux z := (g z * rho (pos z) * B (dz z) (T z (v (pos z)))).
Local Notation l := (aer_trace_coefficient (m%:R : R) k).
Hypotheses (a0 : 0 <= a)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r)
  (mean : forall y, S y -> @allard_is_finite_mean_curvature R n m S y (h y)).

(** Source for [aer_normal_test_integral]: blueprint in:frequency,
    eq:in:normalflux. Keep the integral of the reference weight
    until applying Proposition 7.4. *)
Theorem aer_normal_test_integral (D0 A : R) :
  int (fun z => r^+2 * (f z * tilt z)) D0 ->
  int (fun z => r^+2 * (f z * wt z)) A ->
  exists F : R, int (fun z => flux z) F /\
    `|D0-F| <= l*A + 2*k*(d*r)*D0.
Proof.
move=> ei ai.
have [D [Y [dp dy field]]] := aer_displacement_field tube.
have [F [ji fi]] := aer_radial_integral_identity (aer_tube_open tube) var stationary
  proper (aer_nearest_class_one tube).1 ck ks p3 r0 radial outside a dy.
exists F; split=> //.
apply: (aer_integrated_trace_error var.1 ei ji ai).
apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V)
  _ _ (radon_support_complement_null var.1 var.2))=> z sz.
have [uq sq] := @aer_bundle_support R n m U V var z sz.
have sy := aer_tube_range tube uq.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S
  (base z) (aer_tube_manifold tube) sy.
have trace := aer_normal_trace tube uq (inc z).2 (norm_class_one_differential dp uq)
  form (mean sy).
have tx : 0 <= t (pos z) by rewrite (radial.1 _ uq) sqr_ge0.
have f0 := mulr_ge0 a0 (andP (aer_phi_bounds p r tx)).1.
have sm : f z <> 0 -> N (dz z) <= d*r.
  move=> nz; apply: (height uq sq).
  case: (leP (r^+2) (t (pos z)))=> // high; exfalso; apply: nz.
  have p0 := leq_trans (erefl true : (1 <= 3)%N) p3.
  by rewrite (aer_phi_outside p0 r0 high) mulr0.
rewrite /= (field _ uq).
exact: (@aer_trace_error R m%:R k (N (dz z)) (N (h (base z))) (w (base z))
  (wt z) (tilt z) (B (h (base z)) (dz z)) _ (f z) d r (ler0n _ _)
  (aer_tube_curvature tube) (aer_tube_tilt_nonnegative tube z) f0 sm
  (inner_cauchy hB _ _) trace erefl).
Qed.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Hypothesis tang : forall x, U x -> tau (P x) (v x) = v x.
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation factor z := (aer_radial_factor (inc z).2 (v (pos z))).

(** Source for [aer_tube_normal_pair]: blueprint in:frequency.
    The displacement is perpendicular to the horizontal radial
    vector. *)
Lemma aer_tube_normal_pair x : U x -> B (disp x) (v x) = 0.
Proof.
move=> ux.
have sy := aer_tube_range tube ux.
have pr := @allard_finite_tangent_projector_rank R n m S 2%N (P x) isT
  (aer_tube_manifold tube) sy.
have zero := mk2_height_normal_in_projector_kernel (aer_tube_manifold tube) sy
  (aer_tube_normal tube ux).
by rewrite -(tang ux) -(orthogonal_projector_symmetric pr) zero (bil0l (inner_bilinear hB)).
Qed.

(** Source for [aer_normal_frequency_tube]: OpenAI (2026), Lemma 8.2,
    blueprint in:frequency, eq:in:normalflux and eq:in:normalfrequency.
    The last moment concerns the reference measure in the
    weight comparison. *)
Theorem aer_normal_frequency_tube (D0 A H0 R0 C eta : R) :
  int (fun z => r^+2 * (f z * tilt z)) D0 ->
  int (fun z => r^+2 * (f z * wt z)) A ->
  int (fun z => g z * (N (dz z))^+2 * factor z) H0 ->
  int (fun z => g z * (rho (pos z))^+2 * b z) R0 ->
  0 < H0 -> A <= C*r^+2*(H0 + d^+2*D0) ->
  l*C*r^+2*d^+2 + 2*k*(d*r) <= eta ->
  (exists F : R, [ /\ int (fun z => flux z) F,
     F^+2 <= R0*H0 & `|D0-F| <= l*C*r^+2*H0 + eta*D0 ]) /\
  D0/H0 <= Num.sqrt (R0/H0) + l*C*r^+2 + eta*(D0/H0).
Proof.
move=> ei ai hi ri h0 al small.
have [F [fi err]] := aer_normal_test_integral ei ai.
have tx z : 0 <= t (pos z) by rewrite (radial.1 _ (set_valP z)) sqr_ge0.
have e0 : 0 <= D0.
  apply: (aer_real_integral_nonnegative var.1 ei).
  apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
  exact: (mulr_ge0 (sqr_ge0 _) (mulr_ge0
    (mulr_ge0 a0 (andP (aer_phi_bounds p r (tx z))).1) (aer_tube_tilt_nonnegative tube z))).
have normal : measure_almost_everywhere V [set z | 0 <= g z /\
    (g z = 0 \/ B (dz z) (v (pos z)) = 0)].
  apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
  split; first exact (mulr_ge0 a0 (andP (aer_psi_bounds p r (tx z))).1).
  right; exact: (aer_tube_normal_pair (set_valP z)).
have [_ _ sq _] := @aer_normal_flux_integral R n m L V var.1 (fun z => (inc z).2)
  (fun z => v (pos z)) dz (fun z => g z) (fun z => rho (pos z))
  R0 H0 F normal ri hi fi.
have l0 : 0 <= l := addr_ge0 ler01 (mulr_ge0 (mulr_ge0 (ler0n _ _) (ler0n _ _)) (sqr_ge0 _)).
have fine : `|D0-F| <= l*C*r^+2*H0 + eta*D0.
  apply: (le_trans (aer_normal_error l0 err al)).
  by rewrite lerD2l ler_wpM2r.
split; first by exists F.
exact: (aer_normal_frequency_of_flux h0 sq fine).
Qed.
End NormalTest.
