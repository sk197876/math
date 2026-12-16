(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The projected measures in the selected energy estimate. *)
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
From Federer Require Import CompactSubmanifoldRectifiable RectifiableSetUP
  HausdorffClosedCoverAgreement BorelRegularMeasureUP BorelFunctionUP
  BorelFunctionBasic TopologicalBorel MeasureFiniteClosure RealExponentialUP
  RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import RadialDifferentiation MassExcess MassLinear
  RateIntegral HeightRate CutHeightRate CutMassRate SignedMassRate CutMoments.
From Federer Require Import RealPower RealPowerContinuity RestrictedIntegralIdentity
  PartialZeroExtension MeasureRestriction MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassMoments InnerRestriction.
From OpenAI2026aer Require Import InnerWeight NormalFrequency InnerTube.
From Federer Require Import MeasureDensity MeasureDensityUP MeasureIntegralBounds.
From OpenAI2026aer Require Import InnerEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectedEnergy.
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
Local Notation rr z := ((bdist (pos z))^+2).
Local Notation rad z := (g z * rr z).

Local Notation T0 := (fun z : L => t (pos z)).
Local Notation disk := [set z : L | T0 z < (3*r/4)^+2].
Local Notation inner f y :=
  (is_measure_integral (measure_restrict V disk) (real_total_integrand f) y%:E).
Local Notation J := (Hom E (Hom E E)).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Variables (Xi : E -> J) (D : E -> Hom E E).
Local Notation weight := (@aer_tube_weight R n m S U Xi D true).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D).
Local Notation square := (fun z : L => (N (dz z))^+2).
Local Notation lo := ((7/16:R)^+p).
Local Notation proj w := (measure_pushforward base (measure_with_density V (real_total_integrand w))).
Local Notation ball := (S `&` [set y | s y < (3*r/4)^+2]).

(** Source for [aer_inner_projected_value]: blueprint st:measures,
    eq:st:measures and in:finish, eq:in:selectedenergy. The integral
    on the inner tube is the mass of the projected measure on the
    corresponding base ball. *)
Lemma aer_inner_projected_value (w : L -> R) b :
  inner w b -> proj w ball = b%:E.
Proof.
move=> val.
have eqn : base @^-1` ball = disk.
  apply/seteqP; split=> z; first by move=> [_ small].
  by move=> small; split=> //; exact (aer_tube_range tube (set_valP z)).
have md := borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)
  (open_borel_set (aer_inner_tube_open tube dist dp (3*r/4))).
have ext := (@restricted_integral_zero_extension_iff R L V var.1 disk _ _ md).1 val.
rewrite /measure_pushforward eqn (measure_with_density_laws V (real_total_integrand w) disk).
exact (measure_upper_integral_unique (measure_upper_integral_specification _ _) ext.2.1).
Qed.

(** Source for [aer_selected_energy]: blueprint in:finish,
    eq:in:selectedenergy. In the application a is the inverse mth
    power of the radius. The right hand side is uniform on the
    selected radii. *)
Theorem aer_selected_energy (E0 H0 R0 d C M : R) :
  0 <= a -> r <= 1 -> 0 <= d <= 1 -> 0 <= C ->
  aer_weighted_curvature V S s p r a C (aer_mean_field Xi) normd ->
  (forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r) ->
  int (fun z => r^+2*(f z * tilt z)) E0 ->
  int (fun z => g z * (N (dz z))^+2 * factor z) H0 ->
  int (fun z => rad z * b z) R0 ->
  0 <= E0 -> E0 <= M*H0 -> 0 <= H0 ->
  exists B T1 G : R, [ /\ inner square B, proj tilt ball = T1%:E,
    proj weight ball = G%:E &
    a*(B+r^+2*(T1+G)) <= (((2+C)*(1+M)+M)/lo)*H0 ].
Proof.
move=> a0 r1 dd c0 weighted bound ei hi ri e0 energy h0.
have [B [T1 [G [ib it ig le]]]] := aer_inner_energy dist dp var proper ck ks
  p4 r0 outside high tensor dh a0 r1 dd c0 weighted bound ei hi ri e0 energy h0.
exists B,T1,G; split=> //.
- exact (aer_inner_projected_value it).
exact (aer_inner_projected_value ig).
Qed.

End SelectedEnergy.
