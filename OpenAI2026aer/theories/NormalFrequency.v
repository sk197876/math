(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The first frequency inequality for a stationary varifold
    in the nearest point tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalFrequency.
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
Variables (d C : R) (h : X -> E) (w : X -> R).
Local Notation curv z := ((N (h (base z)))^+2 + (w (base z))^+2).
Local Notation wt z := (@aer_reference_weight R n S (pos z) (h (base z)) true (w (base z))).
Local Notation l := (aer_trace_coefficient (m%:R : R) k).
Local Notation c := (l*(1+C)).

(** Source for [aer_weighted_curvature]: blueprint ce:weights,
    eq:ce:curvature. Here w is the norm of the derivative of
    mean curvature. *)
Definition aer_weighted_curvature :=
  exists J G : R,
    [ /\ int (fun z => f z * (N (dz z))^+2) J,
      int (fun z => f z * curv z) G & G <= C*J ].

Hypotheses (a0 : 0 <= a) (d0 : 0 <= d) (c0 : 0 <= C)
  (height : forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r)
  (weighted : aer_weighted_curvature).

(** Source for [aer_reference_moment]: blueprint in:new-variables,
    eq:in:weightcomparison, last inequality. *)
Lemma aer_reference_moment (J : R) :
  int (fun z => f z * (N (dz z))^+2) J ->
  exists A : R, int (fun z => r^+2 * (f z * wt z)) A /\ A <= (1+C)*r^+2*J.
Proof.
move=> ji.
have [J' [G [ji' gi le]]] := weighted.
have eqn := EFin_inj (measure_integral_unique ji' ji).
rewrite eqn in le.
exists (r^+2*(J+G)); split.
- have raw := real_total_integral_scale var.1 (r^+2) (real_total_integral_add var.1 ji gi).
  move: raw; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite /aer_reference_weight -mulrDr addrA.
rewrite [(1+C)*_]mulrC -[leRHS]mulrA.
by rewrite ler_wpM2l ?sqr_ge0 // mulrDl mul1r lerD2l.
Qed.

Hypotheses (stationary : var0)
  (mean : forall y, S y -> @allard_is_finite_mean_curvature R n m S y (h y)).

(** Source for [aer_normal_frequency]: OpenAI (2026), Lemma 8.2,
    blueprint in:frequency, eq:in:normalfrequency. *)
Theorem aer_normal_frequency (D0 H0 R0 eta : R) :
  int (fun z => r^+2 * (f z * tilt z)) D0 ->
  int (fun z => g z * (N (dz z))^+2 * factor z) H0 ->
  int (fun z => g z * (bdist (pos z))^+2 * b z) R0 ->
  0 < H0 -> c*r^+2*d^+2 + 2*k*(d*r) <= eta ->
  (exists F0 : R, [ /\ int (fun z => flux z) F0,
     F0^+2 <= R0*H0 & `|D0-F0| <= c*r^+2*H0 + eta*D0 ]) /\
  D0/H0 <= Num.sqrt (R0/H0) + c*r^+2 + eta*(D0/H0).
Proof.
move=> ei hi ri h0 small.
have [J [G [ji gi le _]]] := aer_tube_weight_comparison dist dp var proper ck ks
  p4 r0 outside a0 d0 height ei hi ri.
have [A [ai al]] := aer_reference_moment ji.
have ca := mulr_ge0 (addr_ge0 ler01 c0) (sqr_ge0 r).
have big := le_trans al (ler_wpM2l ca le).
have p3 := leq_trans (erefl true : (3 <= 4)%N) p4.
exact: (aer_normal_frequency_tube var stationary proper ck ks p3 r0
  (aer_base_radius tube dist dp) outside a0 height mean
  (@aer_projected_horizontal R n U m S k tube F dp u) ei ai hi ri h0 big small).
Qed.
End NormalFrequency.
