(** OpenAI (2026), Lemma 2.9. Integration of the two error
    estimates on the bundle. *)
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

From OpenAI2026aer Require Import RealIntegrals IntegralCauchy GaussianBundle GaussianBundleBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianIntegralBounds.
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
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).
Hypothesis geo : aer_gaussian_chart S W A K phi psi C M E F l d.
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
Local Notation back := (aer_chart_lift phi psi K).
Local Notation pull a := (fun z : L => back a (base z)).
Variables (x : Y) (s : R) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W0 := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Local Notation radial :=
  (fun z : L => aer_radial_defect (plane z) (E (phi (base z)) (u (phi (base z))))).
Local Notation bulk := (fun z : L => pull W0 z * en z).
Local Notation edge := (fun z : L => pull tail z * en z).
Local Notation stress := (fun z : L => pull gg z * (tilt z - radial z)).
Variables (g : V -> V) (D : V -> H).
Hypothesis lifted : aer_lifted_gaussian S A K psi M E l d x s f eta g D.
Local Notation dg := (aer_gaussian_field_class lifted).
Local Notation off := (aer_gaussian_field_off lifted).
Local Notation H0 := (@aer_horizontal_test R n m S D).
Local Notation trace0 := (fun z : L => @aer_tilt_test R n m S D (base z) (plane z)).
Local Notation height := (fun z : L => N (pos z - base z)).
Local Notation dn := (@aer_normal_derivative R n m S D0).
Local Notation err := (aer_variation_density tube g D D0).
Local Notation factor t := (@aer_gaussian_geometric_factor R m k t d l).
Variables (a b u0 v0 : R).
Hypotheses (isU : int bulk u0) (isV : int edge v0).
Variable t : R.
Hypothesis small : forall q, U q -> measure_support weight q ->
  patch (p q) -> N (q-p q) <= t.
Local Notation c := (if curved then factor t else 0).
Local Notation div := (@aer_base_divergence R m n S D).

(** Source for [aer_gaussian_error_nonnegative]: blueprint
    eq:lt:gaussian-curved. Both densities of the error measure
    are nonnegative. *)
Lemma aer_gaussian_error_nonnegative : 0 <= u0 /\ 0 <= v0.
Proof.
have [_ [_ [_ [_ [_ [integral _]]]]]] := setting.
have mm := integral.1.1.
have pos z : 0 <= en z := addr_ge0 (aer_tube_tilt_nonnegative tube z)
  (@aer_tube_weight_nonnegative R n m S U Xi D0 curved z).
have cut0 z := @aer_gaussian_bundle_weight R m n S K phi psi U x s h f eta df sp cut z.
have full := measure_almost_everywhere_true mm.
split.
- apply: (aer_real_integral_nonnegative mm isU).
  apply: (measure_almost_everywhere_mono mm _ full)=> z _.
  exact (mulr_ge0 (cut0 z).1 (pos z)).
apply: (aer_real_integral_nonnegative mm isV).
apply: (measure_almost_everywhere_mono mm _ full)=> z _.
exact (mulr_ge0 (cut0 z).2 (pos z)).
Qed.

(** Source for [aer_gaussian_stress_integral]: blueprint
    eq:lt:gaussian-curved. The tilt times the operator error
    is bounded by the same two weighted integrals. *)
Theorem aer_gaussian_stress_integral :
  int trace0 a -> int stress b -> `|a-b| <= 6*d*u0 + 4*v0.
Proof.
move=> ia ib.
have [_ [_ [_ [_ [_ [integral _]]]]]] := setting.
have mm := integral.1.1.
have hi := real_total_integral_add mm (real_total_integral_scale mm (6*d) isU)
  (real_total_integral_scale mm 4 isV).
rewrite -[leRHS]mul1r.
apply: (aer_real_integral_bound mm (real_total_integral_subtract mm ia ib) hi)=> z.
rewrite mul1r.
exact (aer_gaussian_bundle_stress geo tube Xi D0 curved sp cut lifted z).
Qed.

(** Source for [aer_gaussian_geometry_integral]: blueprint lt:gaussian.
    The support assumption on the height suffices for the integral
    comparison, since the complementary set is null. *)
Theorem aer_gaussian_geometry_integral :
  curved = true -> int err a -> a <= factor t * u0 + 8*v0.
Proof.
move=> yes ia.
have [_ [_ [_ [_ [_ [integral _]]]]]] := setting.
have var := integral.1; have mm := var.1.
have hi := real_total_integral_add mm (real_total_integral_scale mm (factor t) isU)
  (real_total_integral_scale mm 8 isV).
apply: (aer_real_integral_le_ae mm ia hi).
apply: (@measure_almost_everywhere_mono R L V0 mm (measure_support V0)
  _ _ (radon_support_complement_null mm var.2))=> z sz.
have [uq sq] := @aer_bundle_support R n m U V0 var z sz.
exact (aer_gaussian_bundle_geometry geo tube Xi D0 sp cut lifted yes
  (@small _ uq sq)).
Qed.
End GaussianIntegralBounds.
