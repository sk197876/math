(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    The two measures in the signed mass on the tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MassMoments.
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
Variable p : nat.
Hypotheses (p2 : (2 <= p)%N) (kw : K `<=` W).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation Z := (base @^-1` K).
Local Notation cut := (aer_restricted_real K).
Local Notation pre := (aer_restricted_real Z).
Local Notation T0 := (fun z : L => t (pos z)).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation norm := (aer_normalised_moment (m%:R-2)).
(** Source for [aer_tube_argument_continuous]: blueprint in:new-variables,
    eq:in:variables. The argument of the radial kernel is
    continuous on the bundle, also at radius zero. *)
Lemma aer_tube_argument_continuous : continuous (T0 : L -> line).
Proof.
have [_ [Dt [st _]]] := aer_base_radius tube dist dp.
move=> z.
exact (continuous_comp (@aer_position_continuous R n m U z)
  (@aer_scalar_continuous_at R n U t (pos z) (norm_class_one_zero st) (set_valP z))).
Qed.

(** Source for [aer_projected_mass_moments]: blueprint in:new-variables,
    eq:in:variables. Properness gives finite mass above K. *)
Theorem aer_projected_mass_moments :
  exists I J, aer_radial_integrals V p (pre T0) (pre (fun _ => 1)) I J.
Proof.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have mk := @aer_projected_measurable R n m U V var P F dp K bk.
have finite : (V Z < +oo)%E :=
  @aer_projected_mass_finite R n m U V var P S K K proper ck ks (@subset_refl X K).
apply: (aer_cut_mass_moments var.1 (radon_borel_regular var.1 var.2) mk
  p2 finite (continuous_subspaceT aer_tube_argument_continuous)).
by move=> z _; rewrite ((aer_base_radius tube dist dp).1 _ (set_valP z)) sqr_ge0.
Qed.

(** Source for [aer_reference_mass_moments]: blueprint in:new-variables,
    eq:in:variables. Compact subsets of the reference surface
    are rectifiable and have finite measure by Federer (1969),
    3.2.14, pp. 251–252. *)
Theorem aer_reference_mass_moments :
  exists I J, aer_radial_integrals Ha p (cut s) (cut (fun _ => 1)) I J.
Proof.
have mh := @hausdorff_measure_is_measure R X m.
have bh := @hausdorff_measure_borel_regular R X m.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have mk := borel_regular_borel_measurable mh bh bk.
have finite := (@compact_submanifold_measure_rectifiable R n m 2 S K isT surface ks ck).2.
have [Ds [field _]] := aer_distance_differential dist.
have cs : {within K, continuous (s : X -> line)}.
  apply: continuous_in_subspaceT=> y ky.
  exact (@aer_scalar_continuous_at R n W s y (norm_class_one_zero field) (@kw y (set_mem ky))).
apply: (aer_cut_mass_moments mh bh mk p2 finite cs).
by move=> y ky; rewrite (aer_distance_square dist (ks ky) (kw ky)) sqr_ge0.
Qed.
(** Source for [aer_tube_mass_rate]: blueprint in:frequency,
    eq:in:horizontalidentity. Use the same signed mass function
    at every radius for which the cutoff is supported in K. *)
Theorem aer_tube_mass_rate (q : R) :
  exists A M : R -> R, forall b : R,
    (forall y, S y -> ~ K y -> (exp (-b))^+2 <= s y) ->
    let r := exp (-b) in
    let a := exp (m%:R*b) in
    let mass := aer_mass_excess S (measure_pushforward P mu) Ha q in
    [ /\ mass (fun y => r^+2*(a*aer_phi p r (s y))) (A b),
      mass (fun y => a*aer_psi p r (s y)*(rho y)^+2) (M b) &
      D A b (-((2-m%:R)*A b+M b)) ].
Proof.
have [I0 [J first]] := aer_projected_mass_moments.
have [B0 [C second]] := aer_reference_mass_moments.
exists (fun b => norm I0 b-q*norm B0 b),
  (fun b => 2*exp (m%:R*b)*J (exp (2*b))-q*(2*exp (m%:R*b)*C (exp (2*b)))).
move=> b outside.
exact: (@aer_signed_mass_rate R L X V Ha base var.1 (@hausdorff_measure_is_measure R X m)
  m p q s rho K S I0 J B0 C b p2 ks (fun z => aer_tube_range tube (set_valP z))
  (fun y ky => aer_distance_square dist (ks ky) (kw ky)) outside first second).
Qed.
End MassMoments.
