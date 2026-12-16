(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The second moment and the higher moments on the inner tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InnerTube.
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
Local Notation Z := (base @^-1` K).
Local Notation T0 := (fun z : L => t (pos z)).
Local Notation len := (fun z : L => N (dz z)).
Local Notation z0 := (aer_restricted_real Z len).
Local Notation disk r := [set z : L | T0 z < r^+2].
Local Notation inner r f y :=
  (is_measure_integral (measure_restrict V (disk r)) (real_total_integrand f) y%:E).

(** Source for [aer_tube_length_continuous]: blueprint in:finish,
    eq:in:selectedenergy. The length of the normal displacement
    depends only on the point. *)
Lemma aer_tube_length_continuous : continuous (len : L -> line).
Proof.
have cf := @aer_projected_continuous R n m U P F dp.
have c0 := inner_metric_continuousB (@aer_position_continuous R n m U) cf.
have norm : continuous (fun q : X => (N q : line)) := norm_continuous.
exact (@continuous_function_composition L X line dz (fun q => N q) c0 norm).
Qed.

(** Source for [aer_inner_tube_open]: blueprint in:finish,
    eq:in:selectedenergy. A strict sublevel set of the squared
    distance is open in the bundle over U. *)
Lemma aer_inner_tube_open (r : R) : open (disk r).
Proof.
exact ((continuousP _).1 (aer_tube_argument_continuous tube dist dp)
  _ (@open_lt R (r^+2))).
Qed.

Variable r : R.
Hypothesis far : forall y, S y -> ~ K y -> r^+2 <= s y.

(** Source for [aer_inner_tube_inside]: blueprint in:finish,
    eq:in:heightlower. The fixed restriction used to differentiate
    the height leaves the inner tube unchanged. *)
Lemma aer_inner_tube_inside : disk r `<=` Z.
Proof.
move=> z small; apply: contrapT=> out.
have high := @far (base z) (aer_tube_range tube (set_valP z)) out.
by move: high; rewrite (lt_geF small).
Qed.

(** Source for [aer_inner_positive_open]: blueprint in:finish,
    eq:in:heightlower. The set of positive heights in the inner
    tube is open even for the restricted displacement. *)
Lemma aer_inner_positive_open : open [set z | (disk r) z /\ 0 < z0 z].
Proof.
have same : [set z | (disk r) z /\ 0 < z0 z] = disk r `&` [set z | 0 < len z].
  by apply/seteqP; split=> z [sz hz]; split=> //;
    rewrite /aer_restricted_real (asboolT (aer_inner_tube_inside sz)) in hz *.
rewrite same; exact (openI (aer_inner_tube_open r)
  ((continuousP _).1 aer_tube_length_continuous _ (@open_gt R 0))).
Qed.

(** Source for [aer_inner_moments]: blueprint in:finish,
    eq:in:heightlower and eq:in:highermoment. The moments are taken
    with respect to the varifold on the inner tube. *)
Theorem aer_inner_moments (beta : R) :
  0 < beta -> exists B G : R,
    inner r (fun z => (len z)^+2) B /\
    inner r (fun z => real_power (len z) beta) G.
Proof.
move=> b0.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have mz := @aer_projected_measurable R n m U V var P F dp K bk.
have md := borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)
  (open_borel_set (aer_inner_tube_open r)).
have [B square] := aer_inner_restriction var proper ck ks mz md aer_inner_tube_inside
  (aer_tube_height_continuous dp) (fun z => sqr_ge0 (len z)).
have [G higher] := aer_inner_power var proper ck ks mz md aer_inner_tube_inside
  aer_tube_length_continuous (fun z => inner_norm_nonnegative hB (dz z)) b0.
by exists B,G.
Qed.

(** Source for [aer_inner_integral_cut]: blueprint in:finish,
    eq:in:heightlower. Inside the small ball either expression for
    the length gives the same integral. *)
Lemma aer_inner_integral_cut (f : R -> R) b :
  inner r (fun z => f (len z)) b -> inner r (fun z => f (z0 z)) b.
Proof.
move=> ib.
have md := borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)
  (open_borel_set (aer_inner_tube_open r)).
have ext := (@restricted_integral_zero_extension_iff R L V var.1 (disk r) _ _ md).1 ib.
have realb := (@aer_restricted_integral R L (disk r) V (fun z => f (len z)) b).1 ext.
apply: (@restricted_integral_zero_extension_iff R L V var.1 (disk r) _ _ md).2.
apply: (@aer_restricted_integral R L (disk r) V (fun z => f (z0 z)) b).2.
have same : aer_restricted_real (disk r) (fun z => f (z0 z)) =
    aer_restricted_real (disk r) (fun z => f (len z)).
  apply: funext=> z; rewrite /aer_restricted_real; case: asboolP=> // sz.
  by rewrite (asboolT (aer_inner_tube_inside sz)).
by rewrite same.
Qed.
End InnerTube.
