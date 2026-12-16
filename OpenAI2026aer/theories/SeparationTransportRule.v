(** OpenAI (2026), Proposition 4.3. The near-contact
    estimate in the coordinates of the parent ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace
  OrthonormalFamilies FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral CompactSupportFunctionUP
  RealMetricBackground NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  InnerNormedTopology MeasureSupport SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition AllardFiniteTangentProjector
  AllardFiniteSecondFundamentalForm AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardProjectionContinuity
  AllardImageVarifoldMaps.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace
  HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff GaussianHorizontal
  OperatorCalculus ChartCoordinates CoordinateGradient FieldLocalisation ShapeTrace
  VariationContinuity ParametricField TangentTensor TubeTilt MassExcess TotalVariation
  MassVariation GaussianCoordinates BundleCut ChartLocal ParametricDivergence
  GaussianProbes SignedTestError SignedChartAction NearestTube NearestDifferential
  TangentRegularity LiftField LiftNormal TensorDerivative MeanField RelativeDerivative
  LiftCurvature ShapeInverse LiftEstimate LiftPointwise CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian BorelJacobian ScaledVariation BundleIntegrals
  VariationTerms LiftStationarity VariationError FlatTube CurvedVariation
  RadialContinuity SelectionChart GaussianDivergence GaussianGeometricError
  PatchLiftContinuity ChartPullback CompactPatchTest.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

From OpenAI2026aer Require Import RealIntegrals IntegralCauchy GaussianBundle GaussianBundleBounds
  GaussianIntegralBounds.

From Federer Require Import PushforwardMeasurableSets RealCurveDerivativeUP
  BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic RadonBorelRegularity
  HausdorffClosedCoverAgreement CompactSupportFunctionUP.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import ProjectedBorel ChartVariation.
From OpenAI2026aer Require Import GaussianBalance GaussianStationarity GaussianAction
  GaussianMeasures.

From Federer Require Import MeasureDensity MeasureAlmostUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import WeightedImage GaussianIdentity SeparationBundle NearHitErrors.

From OpenAI2026aer Require Import SeparationGaussian SeparationRules InheritedGaussianBalance.

From OpenAI2026aer Require Import BaseDilation SeparationCoordinateTransport
  SeparationVariationSupply.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationTransportRule.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (S W : set X) (A K Z : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Variables (y : Y).
Local Notation dil := (aer_base_dilation y l).
Local Notation back0 := (aer_base_inverse y l).
Local Notation push u := (measure_pushforward (back0 : Y -> Y) u).
Local Notation patch := (psi @` K).
Hypothesis geo : aer_gaussian_chart S W (dil @^-1` A) Z
  (back0 \o phi) (psi \o dil) (fun u => l^-1 *: C u) (fun z => l *: M (dil z))
  E F l d.
Local Notation chart := (aer_gaussian_coordinates geo).
Local Notation ck := (aer_gaussian_compact geo).
Local Notation ka := (aer_gaussian_domain geo).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Variables (k : R) (U : set X) (tube : @aer_nearest_tube R n m S U k).
Local Notation surface := (aer_tube_manifold tube).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation plane := (fun z : L => (inc z).2).
Local Notation into := (fun z : L => @aer_tube_range R n m S U k tube (pos z) (set_valP z)).
Variables (Xi : V -> Hom V H) (D0 : V -> H) (curved : bool)
  (V0 : set L -> \bar R) (P0 : V -> H).
Hypothesis setting : aer_selection_tube k S Xi D0 curved V0 P0.
Local Notation weight := (@local_varifold_weight R n m U V0).
Local Notation nu := (measure_pushforward p weight).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation en := (fun z => tilt z + ref z).
Local Notation int a b := (is_measure_integral V0 (real_total_integrand a) b%:E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).

Variable q : nat.
Variable rho : set Y -> \bar R.
Hypotheses (mn : (m <= n)%N) (h : R) (hn : 0 <= h)
  (small : forall x, U x -> measure_support weight x -> N (x-p x) <= h).
Local Notation J0 := (@aer_gaussian_transition_constant R n).
Local Notation cap B0 := (aer_gaussian_error_constant m n k B0).
Local Notation j := ((l^+m)^-1).
Local Notation proj w := (coord (measure_pushforward base
  (measure_with_density V0 (real_total_integrand w)))).

(** Source for [aer_separation_transport_rule]: blueprint
    eq:ct:nearhit-bank and st:scaling. The change of
    coordinates is the same for the four measures
    entering the Gaussian inequality. *)
Theorem aer_separation_transport_rule (p0 B0 gamma t : R) :
  dil @` Z = K -> 1 <= t -> l <= p0 -> 0 <= B0 -> d <= B0 * p0 ->
  (gamma = p0+h \/ [ /\ curved = false, d = 0 & gamma = 0 ]) ->
  forall (na : is_measure (push (coord nu))) (nr : is_radon_measure (push (coord nu)))
    (ha : is_measure (push (coord Ha))) (hr : is_radon_measure (push (coord Ha))),
  aer_total_variation (aer_mass_action na nr ha hr q%:R) (push rho) ->
  @aer_separation_variation_rule R m Z (push (coord nu)) (push (coord Ha)) (push rho)
    (push (proj tilt)) (push (proj ref)) q%:R j t na nr ha hr (cap B0) gamma J0.
Proof.
move=> image t1 size bn db scale.
have eqn mu := @aer_separation_transport_coordinates R n m y l phi psi K Z mu image.
rewrite -(eqn nu) -(eqn Ha) -(eqn (measure_pushforward base
  (measure_with_density V0 (real_total_integrand tilt)))) -(eqn (measure_pushforward base
  (measure_with_density V0 (real_total_integrand ref)))).
move=> na nr ha hr tv.
exact (@aer_separation_variation_supply R m n S W (dil @^-1` A) Z
  (back0 \o phi) (psi \o dil) (fun u => l^-1 *: C u) (fun z => l *: M (dil z))
  E F l d geo k U tube Xi D0 curved V0 P0 setting na nr ha hr q (push rho) tv
  mn h hn (fun x ux sx _ => small ux sx) p0 B0 gamma t t1 size bn db scale).
Qed.
End SeparationTransportRule.
