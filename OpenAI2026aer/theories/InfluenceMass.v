(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The inverse image of the region of influence. *)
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
From Federer Require Import MeasureNullModification.
From OpenAI2026aer Require Import InnerTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfluenceMass.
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
Variable I : set X.
Local Notation proj := (measure_pushforward P mu).
Local Notation base_disk r := (S `&` [set y | s y < r^+2]).
Local Notation influence := ((base @^-1` I) `|` (~` measure_support V)).

(** Source for [aer_influence_projection]: blueprint in:finish,
    eq:in:influencemass. Adjoining the complement of the support
    does not change the mass in any ball. *)
Lemma aer_influence_projection (r : R) :
  V (disk r `&` influence) = proj (base_disk r `&` I).
Proof.
apply: (@measure_null_modification_value R L V var.1 _ _ _
  (radon_support_complement_null var.1 var.2)).
move=> z nz; have sz : measure_support V z by apply: contrapT.
split.
- move=> [small [hit|out]]; last by case: (out sz).
  exact (conj (conj (aer_tube_range tube (set_valP z)) small) hit).
by move=> [[_ small] hit]; split=> //; left.
Qed.

(** Source for [aer_height_off_influence]: blueprint ce:center and
    in:finish, before eq:in:influencemass. Outside the region of
    influence the height vanishes on the support. *)
Lemma aer_height_off_influence :
  (forall x, U x -> measure_support mu x -> K (P x) -> ~ I (P x) -> x = P x) ->
  forall z, ~ influence z -> z0 z = 0.
Proof.
move=> off z outside; rewrite /aer_restricted_real; case: asboolP=> // kz.
have sz : measure_support V z by apply: contrapT=> out; apply: outside; right.
have [uz supp] := aer_bundle_support var sz.
have absent : ~ I (base z) by move=> iz; apply: outside; left.
have same := off _ uz supp kz absent.
by rewrite -same subrr inner_norm0.
Qed.

Variable Q : nat.
Local Notation Ha := (@hausdorff_measure R X m).
Variables (l beta : R).
Local Notation volume r := (Ha (base_disk (l*r) `&` I)).
Local Notation delta C H0 r := (C*(H0/r^+2)*r^+m).

(** Source for [aer_inner_bounds]: blueprint in:finish,
    eq:in:highermoment and eq:in:influencemass. The first estimate
    concerns physical height. The second concerns projected mass. *)
Definition aer_inner_bounds (r H0 C : R) :=
  (forall G, inner (l*r) (fun z => real_power (len z) beta) G ->
    G <= C*real_power H0 (beta/2)*r^+m) /\
  (proj (base_disk (l*r) `&` I) <=
    (Q%:R:R)%:E*volume r + (delta C H0 r)%:E)%E.

(** Source for [aer_selected_inner]: blueprint in:finish,
    eq:in:heightlower to eq:in:influencemass. Apply the two
    geometric bounds on the same inner tube. *)
Theorem aer_selected_inner (r H0 C : R) :
  0 < beta -> (forall y, S y -> ~ K y -> (l*r)^+2 <= s y) ->
  aer_inner_bounds r H0 C ->
  measure_measurable V (disk (l*r)) /\
  open [set z | (disk (l*r)) z /\ 0 < z0 z] /\
  exists B G, inner (l*r) (fun z => (z0 z)^+2) B /\
    inner (l*r) (fun z => real_power (z0 z) beta) G /\
    G <= C*real_power H0 (beta/2)*r^+m /\
    (V (disk (l*r) `&` influence) <=
      (Q%:R:R)%:E*volume r + (delta C H0 r)%:E)%E.
Proof.
move=> b0 far [upper mass].
split.
- exact (borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)
    (open_borel_set (aer_inner_tube_open tube dist dp (l*r)))).
split; first exact (aer_inner_positive_open tube dist dp far).
have [B [G [ib ig]]] := aer_inner_moments tube dist dp var proper ck ks far b0.
exists B, G; split.
- exact (@aer_inner_integral_cut R n m U V S K k W s rho u tube dist F dp var
    (l*r) far (fun x => x^+2) B ib).
split.
- exact (@aer_inner_integral_cut R n m U V S K k W s rho u tube dist F dp var
    (l*r) far (fun x => real_power x beta) G ig).
split; first exact (upper G ig).
by rewrite aer_influence_projection.
Qed.
End InfluenceMass.
