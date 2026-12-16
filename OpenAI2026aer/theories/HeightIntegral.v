(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    Removal of the regularisation at a fixed radius. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightIntegral.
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

(** Source for [aer_height_limit]: blueprint in:frequency,
    the limiting argument after eq:in:heightidentity. *)
Lemma aer_height_limit (u0 v0 b0 : R) :
  (forall eps : R, 0 < eps -> u0 <= v0+eps*b0) -> u0 <= v0.
Proof.
move=> upper.
case: leP=> // gap.
have positive : 0 < `|b0|+1 by have := normr_ge0 b0; lra.
have diff : 0 < u0-v0 by rewrite subr_gt0.
have ep := divr_gt0 diff positive.
have step : b0 < `|b0|+1 by apply: (le_lt_trans (ler_norm _)); rewrite ltrDl.
have strict : v0+(u0-v0)/(`|b0|+1)*b0 < v0+(u0-v0)/(`|b0|+1)*(`|b0|+1).
  by rewrite ltrD2l ltr_pM2l.
have bad := le_lt_trans (upper _ ep) strict.
by rewrite divfK ?gt_eqF // addrC subrK ltxx in bad.
Qed.

(** Source for [aer_height_rate_nonnegative]: blueprint
    in:frequency, eq:in:heightfrequency, lower bound. *)
Lemma aer_height_rate_nonnegative (J0 : R) :
  int (fun z => J z) J0 -> 0 <= J0.
Proof.
move=> ji; apply: (aer_real_integral_nonnegative var.1 ji).
apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
have t0 : 0 <= t (pos z).
  by rewrite ((aer_base_radius tube dist dp).1 _ (set_valP z)) sqr_ge0.
have h0 := mulr_ge0 (divr_ge0 (mulr_ge0 a0 (mulr_ge0 (ler0n R 2) (ler0n R p)))
  (sqr_ge0 r)) (andP (aer_psi_bounds p.-1 r t0)).1.
exact: (mulr_ge0 (mulr_ge0 (mulr_ge0 h0 t0) (sqr_ge0 _))
  (andP (aer_radial_factor_bounds _ _)).1).
Qed.

(** Source for [aer_height_integral]: blueprint in:frequency,
    eq:in:heightidentity and the limiting argument that follows.
    G0 denotes the uncorrected moment with weight psi. *)
Theorem aer_height_integral (J0 G0 F0 : R) :
  int (fun z => J z) J0 -> int (fun z => g z*(N (dz z))^+2) G0 ->
  int (fun z => flux z) F0 ->
  0 <= J0 <= c*G0+2*F0.
Proof.
move=> ji gi fi.
apply/andP; split; first exact: aer_height_rate_nonnegative ji.
have [I [M [ii mi]]] := aer_height_error_moments tube dist dp var proper ck ks
  a p4 r0 outside.
apply: (@aer_height_limit J0 _ (l*I+4*M))=> eps ep.
have [D0 [B0 [left right tr]]] := aer_height_stationarity tube dist dp var proper
  ck ks p4 r0 outside stationary da a0 c0 d0 small ep.
have upper : B0 <= c*G0+2*F0+l*eps*I.
  apply: (aer_real_integral_le_ae var.1 left (real_total_integral_add var.1
    (real_total_integral_add var.1 (real_total_integral_scale var.1 c gi)
      (real_total_integral_scale var.1 2 fi)) (real_total_integral_scale var.1 (l*eps) ii))).
  exact: (measure_almost_everywhere_mono var.1 tr (radon_support_complement_null var.1 var.2)).
have lower : J0 <= B0+4*eps*M.
  apply: (aer_real_integral_le_ae var.1 ji (real_total_integral_add var.1 right
    (real_total_integral_scale var.1 (4*eps) mi))).
  apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
  have uz : U (pos z) := set_valP z.
  have [_ _ _ tq _] := aer_height_size tube dist dp uz.
  have t0 : 0 <= t (pos z) by rewrite ((aer_base_radius tube dist dp).1 _ uz) sqr_ge0.
  have h0 := mulr_ge0 (divr_ge0 (mulr_ge0 a0 (mulr_ge0 (ler0n R 2) (ler0n R p)))
    (sqr_ge0 r)) (andP (aer_psi_bounds p.-1 r t0)).1.
  have step := aer_cancellation_remainder t0 tq (sqr_ge0 _)
    (aer_radial_factor_bounds (inc z).2 (v (pos z))) (sqr_ge0 (N (dz z))) ep.
  rewrite /=.
  have le := ler_wpM2l h0 step.
  rewrite (mulrA (h z) _ (factor z)) (mulrA (h z) _ ((N (dz z))^+2)) in le.
  apply: (le_trans le).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans lower (le_trans (lerD upper (lexx _)) _)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End HeightIntegral.
