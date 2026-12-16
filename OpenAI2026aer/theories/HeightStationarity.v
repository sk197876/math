(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The integral identity for the regularised height test. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightStationarity.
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
Variables C d : R.
Local Notation c := (m%:R+((m%:R+6)*(24*k)+(4 * m%:R+8)*C)*r).
Local Notation l := (4*(m%:R+2)*d^+2+4*d).
Hypotheses (a0 : 0 <= a) (c0 : 0 <= C) (d0 : 0 <= d)
  (small : forall x, U x -> measure_support mu x -> t x < r^+2 ->
    [ /\ N (disp x) <= r, N (disp x) <= d*bdist x & ON (Y x-tau (P x)) <= C*r ]).

(** Source for [aer_psi_integral_identity]: blueprint in:frequency,
    eq:in:heightidentity. Test with the first derivative of the
    radial weight by lowering the exponent by one. *)
Theorem aer_psi_integral_identity (w : E -> E) (D0 : E -> Hom E E) :
  is_norm_class_one_field N N U w D0 ->
  exists I : R, int (fun z => g z * IP (D0 (pos z)) (T z)) I /\
    int (fun z => h z * bdist (pos z) * B (w (pos z)) (T z (v (pos z)))) I.
Proof.
move=> dw.
have p3 : (3 <= p.-1)%N by case: p p4=> [|p0].
have [I [first second]] := aer_radial_integral_identity (aer_tube_open tube) var
  stationary proper (aer_nearest_class_one tube).1 ck ks p3 r0
  (aer_base_radius tube dist dp) outside (a*(2 * p%:R)/r^+2) dw.
exists I; split=> //.
move: first; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
rewrite /aer_psi mulrA mulrA [r^+2 * (_ / _)]mulrC divfK ?gt_eqF ?exprn_gt0 //.
by rewrite !mulrA.
Qed.

(** Source for [aer_height_stationarity]: blueprint in:frequency,
    eq:in:heightidentity. The derivative of the kernel produces
    a multiple of the height integrand at each plane. *)
Theorem aer_height_stationarity (eps : R) :
  0 < eps ->
  exists D0 : E -> Hom E E, exists I : R,
    [ /\ int (fun z => g z * IP (D0 (pos z)) (T z)) I,
      int (fun z => J z * (q (pos z)/(q (pos z)+eps))) I &
      forall z, measure_support V z ->
      g z * IP (D0 (pos z)) (T z) <=
        c*(g z*(N (dz z))^+2)+2*flux z+l*eps*g z ].
Proof.
move=> ep.
have [D0 [field tr]] := aer_tube_height_test tube dist dp da ep (ltW r0) c0 d0.
have [I [first second]] := aer_psi_integral_identity field.
exists D0,I; split=> //.
- move: second; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> z.
  have sq := (aer_base_radius tube dist dp).1 _ (set_valP z).
  rewrite -mulrA (@aer_height_cancellation R n m bdist t v disp eps (pos z) (inc z).2 sq).
  by ring.
move=> z sz.
have [uz supp] := @aer_bundle_support R n m U V var z sz.
have tz : 0 <= t (pos z) by rewrite ((aer_base_radius tube dist dp).1 _ uz) sqr_ge0.
have g0 := mulr_ge0 a0 (andP (aer_psi_bounds p r tz)).1.
case: (ltP (t (pos z)) (r^+2))=> inside; last first.
  have p2 := leq_trans (erefl true : (2 <= 4)%N) p4.
  by rewrite (aer_psi_outside p2 r0 inside) !mulr0 !mul0r !mulr0 !add0r.
have [zr zd dy] := small uz supp inside.
apply: (le_trans (ler_wpM2l g0 (tr _ (inc z).2 uz inside zr zd dy))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End HeightStationarity.
