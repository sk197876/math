(** OpenAI (2026), Lemma 8.1.
    The signed mass tested with the divergence of the collar field. *)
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

From OpenAI2026aer Require Import VariationTerms CurvedVariation MassExcess
  TiltDeviation NormalFrequency ScaledVariation HorizontalError ThinProjection ThinVariation.

From OpenAI2026aer Require Import ThinLift ThinRank.

From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import MassLinear ChartLocal ThinPairing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ThinMass.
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
Variables (Xi : E -> Hom E (Hom E E)) (D0 DF : E -> Hom E E) (Y : E -> E).
Local Notation err := (aer_variation_density tube Y DF D0).
Local Notation test z := (@aer_tilt_test R n m S DF (base z) (inc z).2).
Local Notation dn := (@aer_normal_derivative R n m S D0).
Local Notation wt := (@aer_tube_weight R n m S U Xi D0 true).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation G0 := (@aer_horizontal_test R n m S DF).
Local Notation lc := (@aer_horizontal_constant R m k).
Local Notation cost := (4*k+lc).
Local Notation scale := (a*r^+2).
Variable M : R.
Hypotheses (a0 : 0 <= a) (h0 : 0 <= h) (m0 : 0 <= M)
  (r1 : r <= 1) (dh0 : d*r <= h)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    N (disp x) <= d*r)
  (grad : forall y, S y -> W y -> ON (G0 y) <= M*aer_phi p r (s y))
  (field : forall y, S y -> W y -> N (Y y) <= M*h*r*aer_phi p r (s y)).
Hypotheses (weight : forall y, S y -> W y -> 0 <= phi y <= aer_phi p r (s y))
  (thin : forall y, S y -> W y -> 0 < phi y -> r^+2-s y <= 16*h*s y)
  (rank : forall y, S y -> W y -> exists (b0 : R) (D1 : Hom E E),
    [ /\ `|b0| <= M*phi y,
      (forall v, D1 v = (b0*B (u y) v) *: u y) &
      ON (G0 y-D1) <= M*h*aer_phi p r (s y) ]).
Hypotheses (stationary : var0) (mn : (m <= n)%N)
  (tensor : @aer_reference_tensor R n m S Xi)
  (classY : is_norm_class_one_field N N setT Y DF)
  (off : forall y, S y -> ~ K y -> Y y = 0)
  (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D0)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (tang : forall y, S y -> norm_tangent_cone N S y (Y y)).
Local Notation div := (@aer_base_divergence R m n S DF).
Local Notation nu := (measure_pushforward P mu).
Local Notation Ha := (@hausdorff_measure R X m).
Variable q : R.
Local Notation mass := (aer_mass_excess S nu Ha q).

(** Source for [aer_thin_mass]: blueprint in:collar,
    eq:in:radialfield to eq:in:thinmass. Apply Lemma 2.2
    before separating the error in the divergence caused
    by the inner cutoff. *)
Theorem aer_thin_mass (E0 R0 Z0 : R) :
  int (fun z => r^+2*(f z*tilt z)) E0 ->
  int (fun z => rad z*b z) R0 ->
  int (fun z => r^+2*(f z*wt z)) Z0 ->
  exists A, mass (fun y => scale*div y) A /\
    `|A| <= M*(32*h*R0+c*E0)+M*h*E0 + cost*(M*h)*(E0+Z0).
Proof.
move=> ei ri zi.
have flat : true = false -> forall y, S y -> forall u v, Xi y u v = 0 by [].
have [A [B0 [v0 [ai bi vi error _]]]] :=
  aer_curved_variation tube tensor var stationary proper ck ks classY off high
    dh tang mn curv flat q.
exists (scale*A); split.
- have mm : is_measure nu :=
    measure_pushforward_is_measure P (local_varifold_weight_is_measure var).
  have lin := aer_mass_linear mm (@hausdorff_measure_is_measure R X m) scale 0 ai ai.
  rewrite mul0r addr0 in lin.
  move: lin; congr (aer_mass_excess _ _ _ _ _ _).
  by apply: funext=> y; rewrite mul0r addr0.
have test0 := aer_thin_pairing_integral dist dp var p4 r0 a0 h0 m0
  height weight thin rank bi ri ei.
have err0 := aer_thin_lift_integral dist var p4 r0 a0 h0 m0 r1 dh0
  height grad field vi ei zi.
have sp := mulr_ge0 a0 (sqr_ge0 r).
rewrite -[scale*A](subrK (scale*B0)) addrC.
apply: (le_trans (ler_normD _ _)).
apply: (lerD test0).
rewrite -mulrBr normrM (ger0_norm sp).
exact (le_trans (ler_wpM2l sp error) err0).
Qed.

End ThinMass.
