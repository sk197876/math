(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The ambient derivative and the trace on the support. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightDerivative.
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

(** Source for [aer_displacement_square]: blueprint in:frequency,
    after eq:in:heightidentity. The nearest point differential
    takes values in the tangent space. *)
Lemma aer_displacement_square :
  exists Y : E -> H, is_norm_class_one_field N abs U (fun x => (N (disp x))^+2) Y /\
    forall x y, U x -> Y x y = 2*B (disp x) y.
Proof.
have [L0 [J [dl dj eqn]]] := aer_displacement_field tube.
have [Y [dy rule]] := aer_square_field dj.
exists Y; split=> // x y ux.
have tang w (uw : U w) : tau (P w) (L0 w y) = L0 w y.
  apply: (height_projector_fixed surface (aer_tube_range tube uw)).
  exact: (aer_nearest_tangent tube (norm_class_one_differential dl uw)).
have zero := @aer_tube_normal_pair R n m U S k tube (fun w => L0 w y) tang x ux.
rewrite (rule _ _ ux) (eqn _ ux) (linB (hom_eval_linear _)) hom_of_linearE.
by rewrite (bilBr (inner_bilinear hB)) zero subr0.
Qed.

Variable Y : E -> Hom E E.
Hypothesis da : is_norm_class_one_field N N U A Y.
Variable eps : R.
Hypothesis ep : 0 < eps.
Local Notation test := (aer_height_test A t eps disp).

(** Source for [aer_tube_height_test]: blueprint in:frequency,
    eq:in:heightidentity. Compute the derivative on the whole
    tube and estimate its trace wherever the indicated bounds
    for the displacement and the half gradient hold. *)
Theorem aer_tube_height_test (r C d : R) :
  0 <= r -> 0 <= C -> 0 <= d ->
  exists J : E -> Hom E E, is_norm_class_one_field N N U test J /\
    forall x (Q : G), U x -> t x < r^+2 ->
    N (disp x) <= r -> N (disp x) <= d*bdist x -> ON (Y x-tau (P x)) <= C*r ->
    IP (J x) (proj Q) <=
      (m%:R+((m%:R+6)*(24*k)+(4 * m%:R+8)*C)*r)*(N (disp x))^+2+
      2*bdist x*B (disp x) (proj Q (v x))+(4*(m%:R+2)*d^+2+4*d)*eps.
Proof.
move=> r0 c0 d0.
have [sq [Dt [ct dt]]] := aer_base_radius tube dist dp.
have dt' : exists L0 : E -> H, is_norm_class_one_field N abs U t L0 /\
    forall x y, U x -> L0 x y = 2*B (A x) y.
  exists Dt; split=> // x y ux.
  by rewrite (dt _ _ ux) (inner_scalel hB) mulrA.
have [J [cj trace]] := aer_height_test_field m ep da dt' aer_displacement_square.
exists J; split=> // x Q ux inside zr zd small.
have [_ tang _ tq near] := aer_height_size tube dist dp ux.
have [wr zw] := aer_height_centre_bound tube dist dp ux r0 d0 inside zd.
have t0 : 0 <= t x by rewrite (sq _ ux) sqr_ge0.
pose S0 := aer_tangent_plane surface (aer_tube_range tube ux).
have bound := @aer_height_test_trace R n m S0 Q (Y x) (A x) (disp x)
  (t x) r (24*k) C d eps t0 r0 (mulr_ge0 (ler0n R 24) (aer_tube_curvature tube))
  c0 d0 ep tang small zr wr zw tq near.
rewrite (trace _ Q ux).
have pair : 2*B (disp x) (proj Q (A x)) = 2*bdist x*B (disp x) (proj Q (v x)).
  by rewrite (linZ (hom_linear (proj Q))) (inner_scaler hB) mulrA.
by rewrite pair in bound.
Qed.
End HeightDerivative.
